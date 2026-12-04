import Subcubic.UpsilonPrefixPart03

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_05 :
    upsilonUpperBlock 100000000 464 16 = 986499724 ∧
    upsilonUpperBlock 100000000 480 32 = 2021790030 ∧
    upsilonUpperBlock 100000000 512 32 = 1581421886 ∧
    upsilonUpperBlock 100000000 544 32 = 1974035139 ∧
    upsilonUpperBlock 100000000 576 24 = 1612224432 ∧
    upsilonUpperBlock 100000000 600 8 = 200663368 ∧
    upsilonUpperBlock 100000000 608 32 = 1999811998 ∧
    upsilonUpperBlock 100000000 640 32 = 2404430287 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h465 : upsilonUpperTerm 100000000 465 = 320000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h466 : upsilonUpperTerm 100000000 466 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h467 : upsilonUpperTerm 100000000 467 = 100429185 := by
      rw [upsilonUpperTerm_of_factors _ _ [467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h468 : upsilonUpperTerm 100000000 468 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h469 : upsilonUpperTerm 100000000 469 = 137373738 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h470 : upsilonUpperTerm 100000000 470 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h471 : upsilonUpperTerm 100000000 471 = 202564103 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h472 : upsilonUpperTerm 100000000 472 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h473 : upsilonUpperTerm 100000000 473 = 125714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h474 : upsilonUpperTerm 100000000 474 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h475 : upsilonUpperTerm 100000000 475 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h476 : upsilonUpperTerm 100000000 476 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h477 : upsilonUpperTerm 100000000 477 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h478 : upsilonUpperTerm 100000000 478 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h479 : upsilonUpperTerm 100000000 479 = 100418411 := by
      rw [upsilonUpperTerm_of_factors _ _ [479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h480 : upsilonUpperTerm 100000000 480 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 464 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 464 1 = 320000001 := upsilonUpperBlock_step b0 h465
    have b2 : upsilonUpperBlock 100000000 464 2 = 320000001 := upsilonUpperBlock_step b1 h466
    have b3 : upsilonUpperBlock 100000000 464 3 = 420429186 := upsilonUpperBlock_step b2 h467
    have b4 : upsilonUpperBlock 100000000 464 4 = 420429186 := upsilonUpperBlock_step b3 h468
    have b5 : upsilonUpperBlock 100000000 464 5 = 557802924 := upsilonUpperBlock_step b4 h469
    have b6 : upsilonUpperBlock 100000000 464 6 = 557802924 := upsilonUpperBlock_step b5 h470
    have b7 : upsilonUpperBlock 100000000 464 7 = 760367027 := upsilonUpperBlock_step b6 h471
    have b8 : upsilonUpperBlock 100000000 464 8 = 760367027 := upsilonUpperBlock_step b7 h472
    have b9 : upsilonUpperBlock 100000000 464 9 = 886081313 := upsilonUpperBlock_step b8 h473
    have b10 : upsilonUpperBlock 100000000 464 10 = 886081313 := upsilonUpperBlock_step b9 h474
    have b11 : upsilonUpperBlock 100000000 464 11 = 886081313 := upsilonUpperBlock_step b10 h475
    have b12 : upsilonUpperBlock 100000000 464 12 = 886081313 := upsilonUpperBlock_step b11 h476
    have b13 : upsilonUpperBlock 100000000 464 13 = 886081313 := upsilonUpperBlock_step b12 h477
    have b14 : upsilonUpperBlock 100000000 464 14 = 886081313 := upsilonUpperBlock_step b13 h478
    have b15 : upsilonUpperBlock 100000000 464 15 = 986499724 := upsilonUpperBlock_step b14 h479
    have b16 : upsilonUpperBlock 100000000 464 16 = 986499724 := upsilonUpperBlock_step b15 h480
    exact b16
  ·
    have h481 : upsilonUpperTerm 100000000 481 = 123148149 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h482 : upsilonUpperTerm 100000000 482 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h483 : upsilonUpperTerm 100000000 483 = 290909091 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h484 : upsilonUpperTerm 100000000 484 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h485 : upsilonUpperTerm 100000000 485 = 153125001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h486 : upsilonUpperTerm 100000000 486 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h487 : upsilonUpperTerm 100000000 487 = 100411523 := by
      rw [upsilonUpperTerm_of_factors _ _ [487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h488 : upsilonUpperTerm 100000000 488 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h489 : upsilonUpperTerm 100000000 489 = 202469136 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h490 : upsilonUpperTerm 100000000 490 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h491 : upsilonUpperTerm 100000000 491 = 100408164 := by
      rw [upsilonUpperTerm_of_factors _ _ [491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h492 : upsilonUpperTerm 100000000 492 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h493 : upsilonUpperTerm 100000000 493 = 120535715 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h494 : upsilonUpperTerm 100000000 494 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h495 : upsilonUpperTerm 100000000 495 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h496 : upsilonUpperTerm 100000000 496 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h497 : upsilonUpperTerm 100000000 497 = 137142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h498 : upsilonUpperTerm 100000000 498 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h499 : upsilonUpperTerm 100000000 499 = 100401607 := by
      rw [upsilonUpperTerm_of_factors _ _ [499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h500 : upsilonUpperTerm 100000000 500 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h501 : upsilonUpperTerm 100000000 501 = 202409639 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h502 : upsilonUpperTerm 100000000 502 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h503 : upsilonUpperTerm 100000000 503 = 100398407 := by
      rw [upsilonUpperTerm_of_factors _ _ [503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h504 : upsilonUpperTerm 100000000 504 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h505 : upsilonUpperTerm 100000000 505 = 153000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h506 : upsilonUpperTerm 100000000 506 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h507 : upsilonUpperTerm 100000000 507 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h508 : upsilonUpperTerm 100000000 508 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h509 : upsilonUpperTerm 100000000 509 = 100393701 := by
      rw [upsilonUpperTerm_of_factors _ _ [509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h510 : upsilonUpperTerm 100000000 510 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h511 : upsilonUpperTerm 100000000 511 = 137037038 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h512 : upsilonUpperTerm 100000000 512 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 480 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 480 1 = 123148149 := upsilonUpperBlock_step b0 h481
    have b2 : upsilonUpperBlock 100000000 480 2 = 123148149 := upsilonUpperBlock_step b1 h482
    have b3 : upsilonUpperBlock 100000000 480 3 = 414057240 := upsilonUpperBlock_step b2 h483
    have b4 : upsilonUpperBlock 100000000 480 4 = 414057240 := upsilonUpperBlock_step b3 h484
    have b5 : upsilonUpperBlock 100000000 480 5 = 567182241 := upsilonUpperBlock_step b4 h485
    have b6 : upsilonUpperBlock 100000000 480 6 = 567182241 := upsilonUpperBlock_step b5 h486
    have b7 : upsilonUpperBlock 100000000 480 7 = 667593764 := upsilonUpperBlock_step b6 h487
    have b8 : upsilonUpperBlock 100000000 480 8 = 667593764 := upsilonUpperBlock_step b7 h488
    have b9 : upsilonUpperBlock 100000000 480 9 = 870062900 := upsilonUpperBlock_step b8 h489
    have b10 : upsilonUpperBlock 100000000 480 10 = 870062900 := upsilonUpperBlock_step b9 h490
    have b11 : upsilonUpperBlock 100000000 480 11 = 970471064 := upsilonUpperBlock_step b10 h491
    have b12 : upsilonUpperBlock 100000000 480 12 = 970471064 := upsilonUpperBlock_step b11 h492
    have b13 : upsilonUpperBlock 100000000 480 13 = 1091006779 := upsilonUpperBlock_step b12 h493
    have b14 : upsilonUpperBlock 100000000 480 14 = 1091006779 := upsilonUpperBlock_step b13 h494
    have b15 : upsilonUpperBlock 100000000 480 15 = 1091006779 := upsilonUpperBlock_step b14 h495
    have b16 : upsilonUpperBlock 100000000 480 16 = 1091006779 := upsilonUpperBlock_step b15 h496
    have b17 : upsilonUpperBlock 100000000 480 17 = 1228149637 := upsilonUpperBlock_step b16 h497
    have b18 : upsilonUpperBlock 100000000 480 18 = 1228149637 := upsilonUpperBlock_step b17 h498
    have b19 : upsilonUpperBlock 100000000 480 19 = 1328551244 := upsilonUpperBlock_step b18 h499
    have b20 : upsilonUpperBlock 100000000 480 20 = 1328551244 := upsilonUpperBlock_step b19 h500
    have b21 : upsilonUpperBlock 100000000 480 21 = 1530960883 := upsilonUpperBlock_step b20 h501
    have b22 : upsilonUpperBlock 100000000 480 22 = 1530960883 := upsilonUpperBlock_step b21 h502
    have b23 : upsilonUpperBlock 100000000 480 23 = 1631359290 := upsilonUpperBlock_step b22 h503
    have b24 : upsilonUpperBlock 100000000 480 24 = 1631359290 := upsilonUpperBlock_step b23 h504
    have b25 : upsilonUpperBlock 100000000 480 25 = 1784359291 := upsilonUpperBlock_step b24 h505
    have b26 : upsilonUpperBlock 100000000 480 26 = 1784359291 := upsilonUpperBlock_step b25 h506
    have b27 : upsilonUpperBlock 100000000 480 27 = 1784359291 := upsilonUpperBlock_step b26 h507
    have b28 : upsilonUpperBlock 100000000 480 28 = 1784359291 := upsilonUpperBlock_step b27 h508
    have b29 : upsilonUpperBlock 100000000 480 29 = 1884752992 := upsilonUpperBlock_step b28 h509
    have b30 : upsilonUpperBlock 100000000 480 30 = 1884752992 := upsilonUpperBlock_step b29 h510
    have b31 : upsilonUpperBlock 100000000 480 31 = 2021790030 := upsilonUpperBlock_step b30 h511
    have b32 : upsilonUpperBlock 100000000 480 32 = 2021790030 := upsilonUpperBlock_step b31 h512
    exact b32
  ·
    have h513 : upsilonUpperTerm 100000000 513 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h514 : upsilonUpperTerm 100000000 514 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h515 : upsilonUpperTerm 100000000 515 = 152941177 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h516 : upsilonUpperTerm 100000000 516 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h517 : upsilonUpperTerm 100000000 517 = 125217392 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h518 : upsilonUpperTerm 100000000 518 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h519 : upsilonUpperTerm 100000000 519 = 202325582 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h520 : upsilonUpperTerm 100000000 520 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h521 : upsilonUpperTerm 100000000 521 = 100384616 := by
      rw [upsilonUpperTerm_of_factors _ _ [521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h522 : upsilonUpperTerm 100000000 522 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h523 : upsilonUpperTerm 100000000 523 = 100383142 := by
      rw [upsilonUpperTerm_of_factors _ _ [523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h524 : upsilonUpperTerm 100000000 524 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h525 : upsilonUpperTerm 100000000 525 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h526 : upsilonUpperTerm 100000000 526 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h527 : upsilonUpperTerm 100000000 527 = 120000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h528 : upsilonUpperTerm 100000000 528 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h529 : upsilonUpperTerm 100000000 529 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h530 : upsilonUpperTerm 100000000 530 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h531 : upsilonUpperTerm 100000000 531 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h532 : upsilonUpperTerm 100000000 532 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h533 : upsilonUpperTerm 100000000 533 = 122500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h534 : upsilonUpperTerm 100000000 534 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h535 : upsilonUpperTerm 100000000 535 = 152830189 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h536 : upsilonUpperTerm 100000000 536 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h537 : upsilonUpperTerm 100000000 537 = 202247192 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h538 : upsilonUpperTerm 100000000 538 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h539 : upsilonUpperTerm 100000000 539 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h540 : upsilonUpperTerm 100000000 540 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h541 : upsilonUpperTerm 100000000 541 = 100370371 := by
      rw [upsilonUpperTerm_of_factors _ _ [541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h542 : upsilonUpperTerm 100000000 542 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h543 : upsilonUpperTerm 100000000 543 = 202222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h544 : upsilonUpperTerm 100000000 544 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 512 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 512 1 = 0 := upsilonUpperBlock_step b0 h513
    have b2 : upsilonUpperBlock 100000000 512 2 = 0 := upsilonUpperBlock_step b1 h514
    have b3 : upsilonUpperBlock 100000000 512 3 = 152941177 := upsilonUpperBlock_step b2 h515
    have b4 : upsilonUpperBlock 100000000 512 4 = 152941177 := upsilonUpperBlock_step b3 h516
    have b5 : upsilonUpperBlock 100000000 512 5 = 278158569 := upsilonUpperBlock_step b4 h517
    have b6 : upsilonUpperBlock 100000000 512 6 = 278158569 := upsilonUpperBlock_step b5 h518
    have b7 : upsilonUpperBlock 100000000 512 7 = 480484151 := upsilonUpperBlock_step b6 h519
    have b8 : upsilonUpperBlock 100000000 512 8 = 480484151 := upsilonUpperBlock_step b7 h520
    have b9 : upsilonUpperBlock 100000000 512 9 = 580868767 := upsilonUpperBlock_step b8 h521
    have b10 : upsilonUpperBlock 100000000 512 10 = 580868767 := upsilonUpperBlock_step b9 h522
    have b11 : upsilonUpperBlock 100000000 512 11 = 681251909 := upsilonUpperBlock_step b10 h523
    have b12 : upsilonUpperBlock 100000000 512 12 = 681251909 := upsilonUpperBlock_step b11 h524
    have b13 : upsilonUpperBlock 100000000 512 13 = 681251909 := upsilonUpperBlock_step b12 h525
    have b14 : upsilonUpperBlock 100000000 512 14 = 681251909 := upsilonUpperBlock_step b13 h526
    have b15 : upsilonUpperBlock 100000000 512 15 = 801251910 := upsilonUpperBlock_step b14 h527
    have b16 : upsilonUpperBlock 100000000 512 16 = 801251910 := upsilonUpperBlock_step b15 h528
    have b17 : upsilonUpperBlock 100000000 512 17 = 801251910 := upsilonUpperBlock_step b16 h529
    have b18 : upsilonUpperBlock 100000000 512 18 = 801251910 := upsilonUpperBlock_step b17 h530
    have b19 : upsilonUpperBlock 100000000 512 19 = 801251910 := upsilonUpperBlock_step b18 h531
    have b20 : upsilonUpperBlock 100000000 512 20 = 801251910 := upsilonUpperBlock_step b19 h532
    have b21 : upsilonUpperBlock 100000000 512 21 = 923751911 := upsilonUpperBlock_step b20 h533
    have b22 : upsilonUpperBlock 100000000 512 22 = 923751911 := upsilonUpperBlock_step b21 h534
    have b23 : upsilonUpperBlock 100000000 512 23 = 1076582100 := upsilonUpperBlock_step b22 h535
    have b24 : upsilonUpperBlock 100000000 512 24 = 1076582100 := upsilonUpperBlock_step b23 h536
    have b25 : upsilonUpperBlock 100000000 512 25 = 1278829292 := upsilonUpperBlock_step b24 h537
    have b26 : upsilonUpperBlock 100000000 512 26 = 1278829292 := upsilonUpperBlock_step b25 h538
    have b27 : upsilonUpperBlock 100000000 512 27 = 1278829292 := upsilonUpperBlock_step b26 h539
    have b28 : upsilonUpperBlock 100000000 512 28 = 1278829292 := upsilonUpperBlock_step b27 h540
    have b29 : upsilonUpperBlock 100000000 512 29 = 1379199663 := upsilonUpperBlock_step b28 h541
    have b30 : upsilonUpperBlock 100000000 512 30 = 1379199663 := upsilonUpperBlock_step b29 h542
    have b31 : upsilonUpperBlock 100000000 512 31 = 1581421886 := upsilonUpperBlock_step b30 h543
    have b32 : upsilonUpperBlock 100000000 512 32 = 1581421886 := upsilonUpperBlock_step b31 h544
    exact b32
  ·
    have h545 : upsilonUpperTerm 100000000 545 = 152777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h546 : upsilonUpperTerm 100000000 546 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h547 : upsilonUpperTerm 100000000 547 = 100366301 := by
      rw [upsilonUpperTerm_of_factors _ _ [547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h548 : upsilonUpperTerm 100000000 548 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h549 : upsilonUpperTerm 100000000 549 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h550 : upsilonUpperTerm 100000000 550 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h551 : upsilonUpperTerm 100000000 551 = 119047620 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h552 : upsilonUpperTerm 100000000 552 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h553 : upsilonUpperTerm 100000000 553 = 136752137 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h554 : upsilonUpperTerm 100000000 554 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h555 : upsilonUpperTerm 100000000 555 = 316666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h556 : upsilonUpperTerm 100000000 556 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h557 : upsilonUpperTerm 100000000 557 = 100359713 := by
      rw [upsilonUpperTerm_of_factors _ _ [557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h558 : upsilonUpperTerm 100000000 558 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h559 : upsilonUpperTerm 100000000 559 = 122222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h560 : upsilonUpperTerm 100000000 560 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h561 : upsilonUpperTerm 100000000 561 = 270000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h562 : upsilonUpperTerm 100000000 562 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h563 : upsilonUpperTerm 100000000 563 = 100355872 := by
      rw [upsilonUpperTerm_of_factors _ _ [563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h564 : upsilonUpperTerm 100000000 564 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h565 : upsilonUpperTerm 100000000 565 = 152678572 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h566 : upsilonUpperTerm 100000000 566 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h567 : upsilonUpperTerm 100000000 567 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h568 : upsilonUpperTerm 100000000 568 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h569 : upsilonUpperTerm 100000000 569 = 100352113 := by
      rw [upsilonUpperTerm_of_factors _ _ [569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h570 : upsilonUpperTerm 100000000 570 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h571 : upsilonUpperTerm 100000000 571 = 100350878 := by
      rw [upsilonUpperTerm_of_factors _ _ [571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h572 : upsilonUpperTerm 100000000 572 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h573 : upsilonUpperTerm 100000000 573 = 202105264 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h574 : upsilonUpperTerm 100000000 574 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h575 : upsilonUpperTerm 100000000 575 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h576 : upsilonUpperTerm 100000000 576 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 544 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 544 1 = 152777778 := upsilonUpperBlock_step b0 h545
    have b2 : upsilonUpperBlock 100000000 544 2 = 152777778 := upsilonUpperBlock_step b1 h546
    have b3 : upsilonUpperBlock 100000000 544 3 = 253144079 := upsilonUpperBlock_step b2 h547
    have b4 : upsilonUpperBlock 100000000 544 4 = 253144079 := upsilonUpperBlock_step b3 h548
    have b5 : upsilonUpperBlock 100000000 544 5 = 253144079 := upsilonUpperBlock_step b4 h549
    have b6 : upsilonUpperBlock 100000000 544 6 = 253144079 := upsilonUpperBlock_step b5 h550
    have b7 : upsilonUpperBlock 100000000 544 7 = 372191699 := upsilonUpperBlock_step b6 h551
    have b8 : upsilonUpperBlock 100000000 544 8 = 372191699 := upsilonUpperBlock_step b7 h552
    have b9 : upsilonUpperBlock 100000000 544 9 = 508943836 := upsilonUpperBlock_step b8 h553
    have b10 : upsilonUpperBlock 100000000 544 10 = 508943836 := upsilonUpperBlock_step b9 h554
    have b11 : upsilonUpperBlock 100000000 544 11 = 825610503 := upsilonUpperBlock_step b10 h555
    have b12 : upsilonUpperBlock 100000000 544 12 = 825610503 := upsilonUpperBlock_step b11 h556
    have b13 : upsilonUpperBlock 100000000 544 13 = 925970216 := upsilonUpperBlock_step b12 h557
    have b14 : upsilonUpperBlock 100000000 544 14 = 925970216 := upsilonUpperBlock_step b13 h558
    have b15 : upsilonUpperBlock 100000000 544 15 = 1048192439 := upsilonUpperBlock_step b14 h559
    have b16 : upsilonUpperBlock 100000000 544 16 = 1048192439 := upsilonUpperBlock_step b15 h560
    have b17 : upsilonUpperBlock 100000000 544 17 = 1318192440 := upsilonUpperBlock_step b16 h561
    have b18 : upsilonUpperBlock 100000000 544 18 = 1318192440 := upsilonUpperBlock_step b17 h562
    have b19 : upsilonUpperBlock 100000000 544 19 = 1418548312 := upsilonUpperBlock_step b18 h563
    have b20 : upsilonUpperBlock 100000000 544 20 = 1418548312 := upsilonUpperBlock_step b19 h564
    have b21 : upsilonUpperBlock 100000000 544 21 = 1571226884 := upsilonUpperBlock_step b20 h565
    have b22 : upsilonUpperBlock 100000000 544 22 = 1571226884 := upsilonUpperBlock_step b21 h566
    have b23 : upsilonUpperBlock 100000000 544 23 = 1571226884 := upsilonUpperBlock_step b22 h567
    have b24 : upsilonUpperBlock 100000000 544 24 = 1571226884 := upsilonUpperBlock_step b23 h568
    have b25 : upsilonUpperBlock 100000000 544 25 = 1671578997 := upsilonUpperBlock_step b24 h569
    have b26 : upsilonUpperBlock 100000000 544 26 = 1671578997 := upsilonUpperBlock_step b25 h570
    have b27 : upsilonUpperBlock 100000000 544 27 = 1771929875 := upsilonUpperBlock_step b26 h571
    have b28 : upsilonUpperBlock 100000000 544 28 = 1771929875 := upsilonUpperBlock_step b27 h572
    have b29 : upsilonUpperBlock 100000000 544 29 = 1974035139 := upsilonUpperBlock_step b28 h573
    have b30 : upsilonUpperBlock 100000000 544 30 = 1974035139 := upsilonUpperBlock_step b29 h574
    have b31 : upsilonUpperBlock 100000000 544 31 = 1974035139 := upsilonUpperBlock_step b30 h575
    have b32 : upsilonUpperBlock 100000000 544 32 = 1974035139 := upsilonUpperBlock_step b31 h576
    exact b32
  ·
    have h577 : upsilonUpperTerm 100000000 577 = 100347223 := by
      rw [upsilonUpperTerm_of_factors _ _ [577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h578 : upsilonUpperTerm 100000000 578 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h579 : upsilonUpperTerm 100000000 579 = 202083334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h580 : upsilonUpperTerm 100000000 580 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h581 : upsilonUpperTerm 100000000 581 = 136585366 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h582 : upsilonUpperTerm 100000000 582 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h583 : upsilonUpperTerm 100000000 583 = 124615385 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h584 : upsilonUpperTerm 100000000 584 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h585 : upsilonUpperTerm 100000000 585 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h586 : upsilonUpperTerm 100000000 586 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h587 : upsilonUpperTerm 100000000 587 = 100341297 := by
      rw [upsilonUpperTerm_of_factors _ _ [587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h588 : upsilonUpperTerm 100000000 588 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h589 : upsilonUpperTerm 100000000 589 = 118518519 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h590 : upsilonUpperTerm 100000000 590 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h591 : upsilonUpperTerm 100000000 591 = 202040817 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h592 : upsilonUpperTerm 100000000 592 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h593 : upsilonUpperTerm 100000000 593 = 100337838 := by
      rw [upsilonUpperTerm_of_factors _ _ [593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h594 : upsilonUpperTerm 100000000 594 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h595 : upsilonUpperTerm 100000000 595 = 225000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h596 : upsilonUpperTerm 100000000 596 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h597 : upsilonUpperTerm 100000000 597 = 202020203 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h598 : upsilonUpperTerm 100000000 598 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h599 : upsilonUpperTerm 100000000 599 = 100334449 := by
      rw [upsilonUpperTerm_of_factors _ _ [599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h600 : upsilonUpperTerm 100000000 600 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 576 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 576 1 = 100347223 := upsilonUpperBlock_step b0 h577
    have b2 : upsilonUpperBlock 100000000 576 2 = 100347223 := upsilonUpperBlock_step b1 h578
    have b3 : upsilonUpperBlock 100000000 576 3 = 302430557 := upsilonUpperBlock_step b2 h579
    have b4 : upsilonUpperBlock 100000000 576 4 = 302430557 := upsilonUpperBlock_step b3 h580
    have b5 : upsilonUpperBlock 100000000 576 5 = 439015923 := upsilonUpperBlock_step b4 h581
    have b6 : upsilonUpperBlock 100000000 576 6 = 439015923 := upsilonUpperBlock_step b5 h582
    have b7 : upsilonUpperBlock 100000000 576 7 = 563631308 := upsilonUpperBlock_step b6 h583
    have b8 : upsilonUpperBlock 100000000 576 8 = 563631308 := upsilonUpperBlock_step b7 h584
    have b9 : upsilonUpperBlock 100000000 576 9 = 563631308 := upsilonUpperBlock_step b8 h585
    have b10 : upsilonUpperBlock 100000000 576 10 = 563631308 := upsilonUpperBlock_step b9 h586
    have b11 : upsilonUpperBlock 100000000 576 11 = 663972605 := upsilonUpperBlock_step b10 h587
    have b12 : upsilonUpperBlock 100000000 576 12 = 663972605 := upsilonUpperBlock_step b11 h588
    have b13 : upsilonUpperBlock 100000000 576 13 = 782491124 := upsilonUpperBlock_step b12 h589
    have b14 : upsilonUpperBlock 100000000 576 14 = 782491124 := upsilonUpperBlock_step b13 h590
    have b15 : upsilonUpperBlock 100000000 576 15 = 984531941 := upsilonUpperBlock_step b14 h591
    have b16 : upsilonUpperBlock 100000000 576 16 = 984531941 := upsilonUpperBlock_step b15 h592
    have b17 : upsilonUpperBlock 100000000 576 17 = 1084869779 := upsilonUpperBlock_step b16 h593
    have b18 : upsilonUpperBlock 100000000 576 18 = 1084869779 := upsilonUpperBlock_step b17 h594
    have b19 : upsilonUpperBlock 100000000 576 19 = 1309869780 := upsilonUpperBlock_step b18 h595
    have b20 : upsilonUpperBlock 100000000 576 20 = 1309869780 := upsilonUpperBlock_step b19 h596
    have b21 : upsilonUpperBlock 100000000 576 21 = 1511889983 := upsilonUpperBlock_step b20 h597
    have b22 : upsilonUpperBlock 100000000 576 22 = 1511889983 := upsilonUpperBlock_step b21 h598
    have b23 : upsilonUpperBlock 100000000 576 23 = 1612224432 := upsilonUpperBlock_step b22 h599
    have b24 : upsilonUpperBlock 100000000 576 24 = 1612224432 := upsilonUpperBlock_step b23 h600
    exact b24
  ·
    have h601 : upsilonUpperTerm 100000000 601 = 100333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h602 : upsilonUpperTerm 100000000 602 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h603 : upsilonUpperTerm 100000000 603 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h604 : upsilonUpperTerm 100000000 604 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h605 : upsilonUpperTerm 100000000 605 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h606 : upsilonUpperTerm 100000000 606 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h607 : upsilonUpperTerm 100000000 607 = 100330034 := by
      rw [upsilonUpperTerm_of_factors _ _ [607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h608 : upsilonUpperTerm 100000000 608 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 600 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 600 1 = 100333334 := upsilonUpperBlock_step b0 h601
    have b2 : upsilonUpperBlock 100000000 600 2 = 100333334 := upsilonUpperBlock_step b1 h602
    have b3 : upsilonUpperBlock 100000000 600 3 = 100333334 := upsilonUpperBlock_step b2 h603
    have b4 : upsilonUpperBlock 100000000 600 4 = 100333334 := upsilonUpperBlock_step b3 h604
    have b5 : upsilonUpperBlock 100000000 600 5 = 100333334 := upsilonUpperBlock_step b4 h605
    have b6 : upsilonUpperBlock 100000000 600 6 = 100333334 := upsilonUpperBlock_step b5 h606
    have b7 : upsilonUpperBlock 100000000 600 7 = 200663368 := upsilonUpperBlock_step b6 h607
    have b8 : upsilonUpperBlock 100000000 600 8 = 200663368 := upsilonUpperBlock_step b7 h608
    exact b8
  ·
    have h609 : upsilonUpperTerm 100000000 609 = 285714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h610 : upsilonUpperTerm 100000000 610 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h611 : upsilonUpperTerm 100000000 611 = 121739131 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h612 : upsilonUpperTerm 100000000 612 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h613 : upsilonUpperTerm 100000000 613 = 100326798 := by
      rw [upsilonUpperTerm_of_factors _ _ [613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h614 : upsilonUpperTerm 100000000 614 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h615 : upsilonUpperTerm 100000000 615 = 315000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h616 : upsilonUpperTerm 100000000 616 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h617 : upsilonUpperTerm 100000000 617 = 100324676 := by
      rw [upsilonUpperTerm_of_factors _ _ [617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h618 : upsilonUpperTerm 100000000 618 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h619 : upsilonUpperTerm 100000000 619 = 100323625 := by
      rw [upsilonUpperTerm_of_factors _ _ [619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h620 : upsilonUpperTerm 100000000 620 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h621 : upsilonUpperTerm 100000000 621 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h622 : upsilonUpperTerm 100000000 622 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h623 : upsilonUpperTerm 100000000 623 = 136363637 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h624 : upsilonUpperTerm 100000000 624 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h625 : upsilonUpperTerm 100000000 625 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h626 : upsilonUpperTerm 100000000 626 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h627 : upsilonUpperTerm 100000000 627 = 266666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h628 : upsilonUpperTerm 100000000 628 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h629 : upsilonUpperTerm 100000000 629 = 118750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h630 : upsilonUpperTerm 100000000 630 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h631 : upsilonUpperTerm 100000000 631 = 100317461 := by
      rw [upsilonUpperTerm_of_factors _ _ [631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h632 : upsilonUpperTerm 100000000 632 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h633 : upsilonUpperTerm 100000000 633 = 201904762 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h634 : upsilonUpperTerm 100000000 634 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h635 : upsilonUpperTerm 100000000 635 = 152380953 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h636 : upsilonUpperTerm 100000000 636 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h637 : upsilonUpperTerm 100000000 637 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h638 : upsilonUpperTerm 100000000 638 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h639 : upsilonUpperTerm 100000000 639 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h640 : upsilonUpperTerm 100000000 640 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 608 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 608 1 = 285714286 := upsilonUpperBlock_step b0 h609
    have b2 : upsilonUpperBlock 100000000 608 2 = 285714286 := upsilonUpperBlock_step b1 h610
    have b3 : upsilonUpperBlock 100000000 608 3 = 407453417 := upsilonUpperBlock_step b2 h611
    have b4 : upsilonUpperBlock 100000000 608 4 = 407453417 := upsilonUpperBlock_step b3 h612
    have b5 : upsilonUpperBlock 100000000 608 5 = 507780215 := upsilonUpperBlock_step b4 h613
    have b6 : upsilonUpperBlock 100000000 608 6 = 507780215 := upsilonUpperBlock_step b5 h614
    have b7 : upsilonUpperBlock 100000000 608 7 = 822780216 := upsilonUpperBlock_step b6 h615
    have b8 : upsilonUpperBlock 100000000 608 8 = 822780216 := upsilonUpperBlock_step b7 h616
    have b9 : upsilonUpperBlock 100000000 608 9 = 923104892 := upsilonUpperBlock_step b8 h617
    have b10 : upsilonUpperBlock 100000000 608 10 = 923104892 := upsilonUpperBlock_step b9 h618
    have b11 : upsilonUpperBlock 100000000 608 11 = 1023428517 := upsilonUpperBlock_step b10 h619
    have b12 : upsilonUpperBlock 100000000 608 12 = 1023428517 := upsilonUpperBlock_step b11 h620
    have b13 : upsilonUpperBlock 100000000 608 13 = 1023428517 := upsilonUpperBlock_step b12 h621
    have b14 : upsilonUpperBlock 100000000 608 14 = 1023428517 := upsilonUpperBlock_step b13 h622
    have b15 : upsilonUpperBlock 100000000 608 15 = 1159792154 := upsilonUpperBlock_step b14 h623
    have b16 : upsilonUpperBlock 100000000 608 16 = 1159792154 := upsilonUpperBlock_step b15 h624
    have b17 : upsilonUpperBlock 100000000 608 17 = 1159792154 := upsilonUpperBlock_step b16 h625
    have b18 : upsilonUpperBlock 100000000 608 18 = 1159792154 := upsilonUpperBlock_step b17 h626
    have b19 : upsilonUpperBlock 100000000 608 19 = 1426458821 := upsilonUpperBlock_step b18 h627
    have b20 : upsilonUpperBlock 100000000 608 20 = 1426458821 := upsilonUpperBlock_step b19 h628
    have b21 : upsilonUpperBlock 100000000 608 21 = 1545208822 := upsilonUpperBlock_step b20 h629
    have b22 : upsilonUpperBlock 100000000 608 22 = 1545208822 := upsilonUpperBlock_step b21 h630
    have b23 : upsilonUpperBlock 100000000 608 23 = 1645526283 := upsilonUpperBlock_step b22 h631
    have b24 : upsilonUpperBlock 100000000 608 24 = 1645526283 := upsilonUpperBlock_step b23 h632
    have b25 : upsilonUpperBlock 100000000 608 25 = 1847431045 := upsilonUpperBlock_step b24 h633
    have b26 : upsilonUpperBlock 100000000 608 26 = 1847431045 := upsilonUpperBlock_step b25 h634
    have b27 : upsilonUpperBlock 100000000 608 27 = 1999811998 := upsilonUpperBlock_step b26 h635
    have b28 : upsilonUpperBlock 100000000 608 28 = 1999811998 := upsilonUpperBlock_step b27 h636
    have b29 : upsilonUpperBlock 100000000 608 29 = 1999811998 := upsilonUpperBlock_step b28 h637
    have b30 : upsilonUpperBlock 100000000 608 30 = 1999811998 := upsilonUpperBlock_step b29 h638
    have b31 : upsilonUpperBlock 100000000 608 31 = 1999811998 := upsilonUpperBlock_step b30 h639
    have b32 : upsilonUpperBlock 100000000 608 32 = 1999811998 := upsilonUpperBlock_step b31 h640
    exact b32
  ·
    have h641 : upsilonUpperTerm 100000000 641 = 100312501 := by
      rw [upsilonUpperTerm_of_factors _ _ [641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h642 : upsilonUpperTerm 100000000 642 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h643 : upsilonUpperTerm 100000000 643 = 100311527 := by
      rw [upsilonUpperTerm_of_factors _ _ [643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h644 : upsilonUpperTerm 100000000 644 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h645 : upsilonUpperTerm 100000000 645 = 314285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h646 : upsilonUpperTerm 100000000 646 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h647 : upsilonUpperTerm 100000000 647 = 100309598 := by
      rw [upsilonUpperTerm_of_factors _ _ [647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h648 : upsilonUpperTerm 100000000 648 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h649 : upsilonUpperTerm 100000000 649 = 124137932 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h650 : upsilonUpperTerm 100000000 650 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h651 : upsilonUpperTerm 100000000 651 = 284444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h652 : upsilonUpperTerm 100000000 652 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h653 : upsilonUpperTerm 100000000 653 = 100306749 := by
      rw [upsilonUpperTerm_of_factors _ _ [653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h654 : upsilonUpperTerm 100000000 654 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h655 : upsilonUpperTerm 100000000 655 = 152307693 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h656 : upsilonUpperTerm 100000000 656 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h657 : upsilonUpperTerm 100000000 657 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h658 : upsilonUpperTerm 100000000 658 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h659 : upsilonUpperTerm 100000000 659 = 100303952 := by
      rw [upsilonUpperTerm_of_factors _ _ [659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h660 : upsilonUpperTerm 100000000 660 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h661 : upsilonUpperTerm 100000000 661 = 100303031 := by
      rw [upsilonUpperTerm_of_factors _ _ [661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h662 : upsilonUpperTerm 100000000 662 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h663 : upsilonUpperTerm 100000000 663 = 262500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h664 : upsilonUpperTerm 100000000 664 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h665 : upsilonUpperTerm 100000000 665 = 222222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h666 : upsilonUpperTerm 100000000 666 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h667 : upsilonUpperTerm 100000000 667 = 116883117 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h668 : upsilonUpperTerm 100000000 668 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h669 : upsilonUpperTerm 100000000 669 = 201801802 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h670 : upsilonUpperTerm 100000000 670 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h671 : upsilonUpperTerm 100000000 671 = 124000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h672 : upsilonUpperTerm 100000000 672 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 640 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 640 1 = 100312501 := upsilonUpperBlock_step b0 h641
    have b2 : upsilonUpperBlock 100000000 640 2 = 100312501 := upsilonUpperBlock_step b1 h642
    have b3 : upsilonUpperBlock 100000000 640 3 = 200624028 := upsilonUpperBlock_step b2 h643
    have b4 : upsilonUpperBlock 100000000 640 4 = 200624028 := upsilonUpperBlock_step b3 h644
    have b5 : upsilonUpperBlock 100000000 640 5 = 514909743 := upsilonUpperBlock_step b4 h645
    have b6 : upsilonUpperBlock 100000000 640 6 = 514909743 := upsilonUpperBlock_step b5 h646
    have b7 : upsilonUpperBlock 100000000 640 7 = 615219341 := upsilonUpperBlock_step b6 h647
    have b8 : upsilonUpperBlock 100000000 640 8 = 615219341 := upsilonUpperBlock_step b7 h648
    have b9 : upsilonUpperBlock 100000000 640 9 = 739357273 := upsilonUpperBlock_step b8 h649
    have b10 : upsilonUpperBlock 100000000 640 10 = 739357273 := upsilonUpperBlock_step b9 h650
    have b11 : upsilonUpperBlock 100000000 640 11 = 1023801718 := upsilonUpperBlock_step b10 h651
    have b12 : upsilonUpperBlock 100000000 640 12 = 1023801718 := upsilonUpperBlock_step b11 h652
    have b13 : upsilonUpperBlock 100000000 640 13 = 1124108467 := upsilonUpperBlock_step b12 h653
    have b14 : upsilonUpperBlock 100000000 640 14 = 1124108467 := upsilonUpperBlock_step b13 h654
    have b15 : upsilonUpperBlock 100000000 640 15 = 1276416160 := upsilonUpperBlock_step b14 h655
    have b16 : upsilonUpperBlock 100000000 640 16 = 1276416160 := upsilonUpperBlock_step b15 h656
    have b17 : upsilonUpperBlock 100000000 640 17 = 1276416160 := upsilonUpperBlock_step b16 h657
    have b18 : upsilonUpperBlock 100000000 640 18 = 1276416160 := upsilonUpperBlock_step b17 h658
    have b19 : upsilonUpperBlock 100000000 640 19 = 1376720112 := upsilonUpperBlock_step b18 h659
    have b20 : upsilonUpperBlock 100000000 640 20 = 1376720112 := upsilonUpperBlock_step b19 h660
    have b21 : upsilonUpperBlock 100000000 640 21 = 1477023143 := upsilonUpperBlock_step b20 h661
    have b22 : upsilonUpperBlock 100000000 640 22 = 1477023143 := upsilonUpperBlock_step b21 h662
    have b23 : upsilonUpperBlock 100000000 640 23 = 1739523144 := upsilonUpperBlock_step b22 h663
    have b24 : upsilonUpperBlock 100000000 640 24 = 1739523144 := upsilonUpperBlock_step b23 h664
    have b25 : upsilonUpperBlock 100000000 640 25 = 1961745367 := upsilonUpperBlock_step b24 h665
    have b26 : upsilonUpperBlock 100000000 640 26 = 1961745367 := upsilonUpperBlock_step b25 h666
    have b27 : upsilonUpperBlock 100000000 640 27 = 2078628484 := upsilonUpperBlock_step b26 h667
    have b28 : upsilonUpperBlock 100000000 640 28 = 2078628484 := upsilonUpperBlock_step b27 h668
    have b29 : upsilonUpperBlock 100000000 640 29 = 2280430286 := upsilonUpperBlock_step b28 h669
    have b30 : upsilonUpperBlock 100000000 640 30 = 2280430286 := upsilonUpperBlock_step b29 h670
    have b31 : upsilonUpperBlock 100000000 640 31 = 2404430287 := upsilonUpperBlock_step b30 h671
    have b32 : upsilonUpperBlock 100000000 640 32 = 2404430287 := upsilonUpperBlock_step b31 h672
    exact b32

end Subcubic.UpsilonFinite
