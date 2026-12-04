import Subcubic.Wheel210UpsilonPrefixPart03

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_05 :
    wheelUpsilonUpperBlock 100000000 480 32 = 745697266 ∧
    wheelUpsilonUpperBlock 100000000 512 4 = 0 ∧
    wheelUpsilonUpperBlock 100000000 516 28 = 668855523 ∧
    wheelUpsilonUpperBlock 100000000 544 32 = 743054720 ∧
    wheelUpsilonUpperBlock 100000000 576 32 = 845158079 ∧
    wheelUpsilonUpperBlock 100000000 608 32 = 641781692 ∧
    wheelUpsilonUpperBlock 100000000 640 18 = 525378307 ∧
    wheelUpsilonUpperBlock 100000000 658 14 = 441490101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h481 : wheelUpsilonUpperTerm 100000000 481 = 123148149 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h482 : wheelUpsilonUpperTerm 100000000 482 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h483 : wheelUpsilonUpperTerm 100000000 483 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h484 : wheelUpsilonUpperTerm 100000000 484 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h485 : wheelUpsilonUpperTerm 100000000 485 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h486 : wheelUpsilonUpperTerm 100000000 486 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h487 : wheelUpsilonUpperTerm 100000000 487 = 100411523 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h488 : wheelUpsilonUpperTerm 100000000 488 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h489 : wheelUpsilonUpperTerm 100000000 489 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h490 : wheelUpsilonUpperTerm 100000000 490 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h491 : wheelUpsilonUpperTerm 100000000 491 = 100408164 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h492 : wheelUpsilonUpperTerm 100000000 492 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h493 : wheelUpsilonUpperTerm 100000000 493 = 120535715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h494 : wheelUpsilonUpperTerm 100000000 494 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h495 : wheelUpsilonUpperTerm 100000000 495 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h496 : wheelUpsilonUpperTerm 100000000 496 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h497 : wheelUpsilonUpperTerm 100000000 497 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h498 : wheelUpsilonUpperTerm 100000000 498 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h499 : wheelUpsilonUpperTerm 100000000 499 = 100401607 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h500 : wheelUpsilonUpperTerm 100000000 500 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h501 : wheelUpsilonUpperTerm 100000000 501 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h502 : wheelUpsilonUpperTerm 100000000 502 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h503 : wheelUpsilonUpperTerm 100000000 503 = 100398407 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h504 : wheelUpsilonUpperTerm 100000000 504 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h505 : wheelUpsilonUpperTerm 100000000 505 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h506 : wheelUpsilonUpperTerm 100000000 506 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h507 : wheelUpsilonUpperTerm 100000000 507 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h508 : wheelUpsilonUpperTerm 100000000 508 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h509 : wheelUpsilonUpperTerm 100000000 509 = 100393701 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h510 : wheelUpsilonUpperTerm 100000000 510 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h511 : wheelUpsilonUpperTerm 100000000 511 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h512 : wheelUpsilonUpperTerm 100000000 512 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 480 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 480 1 = 123148149 := wheelUpsilonUpperBlock_step b0 h481
    have b2 : wheelUpsilonUpperBlock 100000000 480 2 = 123148149 := wheelUpsilonUpperBlock_step b1 h482
    have b3 : wheelUpsilonUpperBlock 100000000 480 3 = 123148149 := wheelUpsilonUpperBlock_step b2 h483
    have b4 : wheelUpsilonUpperBlock 100000000 480 4 = 123148149 := wheelUpsilonUpperBlock_step b3 h484
    have b5 : wheelUpsilonUpperBlock 100000000 480 5 = 123148149 := wheelUpsilonUpperBlock_step b4 h485
    have b6 : wheelUpsilonUpperBlock 100000000 480 6 = 123148149 := wheelUpsilonUpperBlock_step b5 h486
    have b7 : wheelUpsilonUpperBlock 100000000 480 7 = 223559672 := wheelUpsilonUpperBlock_step b6 h487
    have b8 : wheelUpsilonUpperBlock 100000000 480 8 = 223559672 := wheelUpsilonUpperBlock_step b7 h488
    have b9 : wheelUpsilonUpperBlock 100000000 480 9 = 223559672 := wheelUpsilonUpperBlock_step b8 h489
    have b10 : wheelUpsilonUpperBlock 100000000 480 10 = 223559672 := wheelUpsilonUpperBlock_step b9 h490
    have b11 : wheelUpsilonUpperBlock 100000000 480 11 = 323967836 := wheelUpsilonUpperBlock_step b10 h491
    have b12 : wheelUpsilonUpperBlock 100000000 480 12 = 323967836 := wheelUpsilonUpperBlock_step b11 h492
    have b13 : wheelUpsilonUpperBlock 100000000 480 13 = 444503551 := wheelUpsilonUpperBlock_step b12 h493
    have b14 : wheelUpsilonUpperBlock 100000000 480 14 = 444503551 := wheelUpsilonUpperBlock_step b13 h494
    have b15 : wheelUpsilonUpperBlock 100000000 480 15 = 444503551 := wheelUpsilonUpperBlock_step b14 h495
    have b16 : wheelUpsilonUpperBlock 100000000 480 16 = 444503551 := wheelUpsilonUpperBlock_step b15 h496
    have b17 : wheelUpsilonUpperBlock 100000000 480 17 = 444503551 := wheelUpsilonUpperBlock_step b16 h497
    have b18 : wheelUpsilonUpperBlock 100000000 480 18 = 444503551 := wheelUpsilonUpperBlock_step b17 h498
    have b19 : wheelUpsilonUpperBlock 100000000 480 19 = 544905158 := wheelUpsilonUpperBlock_step b18 h499
    have b20 : wheelUpsilonUpperBlock 100000000 480 20 = 544905158 := wheelUpsilonUpperBlock_step b19 h500
    have b21 : wheelUpsilonUpperBlock 100000000 480 21 = 544905158 := wheelUpsilonUpperBlock_step b20 h501
    have b22 : wheelUpsilonUpperBlock 100000000 480 22 = 544905158 := wheelUpsilonUpperBlock_step b21 h502
    have b23 : wheelUpsilonUpperBlock 100000000 480 23 = 645303565 := wheelUpsilonUpperBlock_step b22 h503
    have b24 : wheelUpsilonUpperBlock 100000000 480 24 = 645303565 := wheelUpsilonUpperBlock_step b23 h504
    have b25 : wheelUpsilonUpperBlock 100000000 480 25 = 645303565 := wheelUpsilonUpperBlock_step b24 h505
    have b26 : wheelUpsilonUpperBlock 100000000 480 26 = 645303565 := wheelUpsilonUpperBlock_step b25 h506
    have b27 : wheelUpsilonUpperBlock 100000000 480 27 = 645303565 := wheelUpsilonUpperBlock_step b26 h507
    have b28 : wheelUpsilonUpperBlock 100000000 480 28 = 645303565 := wheelUpsilonUpperBlock_step b27 h508
    have b29 : wheelUpsilonUpperBlock 100000000 480 29 = 745697266 := wheelUpsilonUpperBlock_step b28 h509
    have b30 : wheelUpsilonUpperBlock 100000000 480 30 = 745697266 := wheelUpsilonUpperBlock_step b29 h510
    have b31 : wheelUpsilonUpperBlock 100000000 480 31 = 745697266 := wheelUpsilonUpperBlock_step b30 h511
    have b32 : wheelUpsilonUpperBlock 100000000 480 32 = 745697266 := wheelUpsilonUpperBlock_step b31 h512
    exact b32
  ·
    have h513 : wheelUpsilonUpperTerm 100000000 513 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h514 : wheelUpsilonUpperTerm 100000000 514 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h515 : wheelUpsilonUpperTerm 100000000 515 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h516 : wheelUpsilonUpperTerm 100000000 516 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 512 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 512 1 = 0 := wheelUpsilonUpperBlock_step b0 h513
    have b2 : wheelUpsilonUpperBlock 100000000 512 2 = 0 := wheelUpsilonUpperBlock_step b1 h514
    have b3 : wheelUpsilonUpperBlock 100000000 512 3 = 0 := wheelUpsilonUpperBlock_step b2 h515
    have b4 : wheelUpsilonUpperBlock 100000000 512 4 = 0 := wheelUpsilonUpperBlock_step b3 h516
    exact b4
  ·
    have h517 : wheelUpsilonUpperTerm 100000000 517 = 125217392 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h518 : wheelUpsilonUpperTerm 100000000 518 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h519 : wheelUpsilonUpperTerm 100000000 519 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h520 : wheelUpsilonUpperTerm 100000000 520 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h521 : wheelUpsilonUpperTerm 100000000 521 = 100384616 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h522 : wheelUpsilonUpperTerm 100000000 522 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h523 : wheelUpsilonUpperTerm 100000000 523 = 100383142 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h524 : wheelUpsilonUpperTerm 100000000 524 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h525 : wheelUpsilonUpperTerm 100000000 525 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h526 : wheelUpsilonUpperTerm 100000000 526 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h527 : wheelUpsilonUpperTerm 100000000 527 = 120000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h528 : wheelUpsilonUpperTerm 100000000 528 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h529 : wheelUpsilonUpperTerm 100000000 529 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h530 : wheelUpsilonUpperTerm 100000000 530 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h531 : wheelUpsilonUpperTerm 100000000 531 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h532 : wheelUpsilonUpperTerm 100000000 532 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h533 : wheelUpsilonUpperTerm 100000000 533 = 122500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h534 : wheelUpsilonUpperTerm 100000000 534 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h535 : wheelUpsilonUpperTerm 100000000 535 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h536 : wheelUpsilonUpperTerm 100000000 536 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h537 : wheelUpsilonUpperTerm 100000000 537 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h538 : wheelUpsilonUpperTerm 100000000 538 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h539 : wheelUpsilonUpperTerm 100000000 539 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h540 : wheelUpsilonUpperTerm 100000000 540 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h541 : wheelUpsilonUpperTerm 100000000 541 = 100370371 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h542 : wheelUpsilonUpperTerm 100000000 542 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h543 : wheelUpsilonUpperTerm 100000000 543 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h544 : wheelUpsilonUpperTerm 100000000 544 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 516 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 516 1 = 125217392 := wheelUpsilonUpperBlock_step b0 h517
    have b2 : wheelUpsilonUpperBlock 100000000 516 2 = 125217392 := wheelUpsilonUpperBlock_step b1 h518
    have b3 : wheelUpsilonUpperBlock 100000000 516 3 = 125217392 := wheelUpsilonUpperBlock_step b2 h519
    have b4 : wheelUpsilonUpperBlock 100000000 516 4 = 125217392 := wheelUpsilonUpperBlock_step b3 h520
    have b5 : wheelUpsilonUpperBlock 100000000 516 5 = 225602008 := wheelUpsilonUpperBlock_step b4 h521
    have b6 : wheelUpsilonUpperBlock 100000000 516 6 = 225602008 := wheelUpsilonUpperBlock_step b5 h522
    have b7 : wheelUpsilonUpperBlock 100000000 516 7 = 325985150 := wheelUpsilonUpperBlock_step b6 h523
    have b8 : wheelUpsilonUpperBlock 100000000 516 8 = 325985150 := wheelUpsilonUpperBlock_step b7 h524
    have b9 : wheelUpsilonUpperBlock 100000000 516 9 = 325985150 := wheelUpsilonUpperBlock_step b8 h525
    have b10 : wheelUpsilonUpperBlock 100000000 516 10 = 325985150 := wheelUpsilonUpperBlock_step b9 h526
    have b11 : wheelUpsilonUpperBlock 100000000 516 11 = 445985151 := wheelUpsilonUpperBlock_step b10 h527
    have b12 : wheelUpsilonUpperBlock 100000000 516 12 = 445985151 := wheelUpsilonUpperBlock_step b11 h528
    have b13 : wheelUpsilonUpperBlock 100000000 516 13 = 445985151 := wheelUpsilonUpperBlock_step b12 h529
    have b14 : wheelUpsilonUpperBlock 100000000 516 14 = 445985151 := wheelUpsilonUpperBlock_step b13 h530
    have b15 : wheelUpsilonUpperBlock 100000000 516 15 = 445985151 := wheelUpsilonUpperBlock_step b14 h531
    have b16 : wheelUpsilonUpperBlock 100000000 516 16 = 445985151 := wheelUpsilonUpperBlock_step b15 h532
    have b17 : wheelUpsilonUpperBlock 100000000 516 17 = 568485152 := wheelUpsilonUpperBlock_step b16 h533
    have b18 : wheelUpsilonUpperBlock 100000000 516 18 = 568485152 := wheelUpsilonUpperBlock_step b17 h534
    have b19 : wheelUpsilonUpperBlock 100000000 516 19 = 568485152 := wheelUpsilonUpperBlock_step b18 h535
    have b20 : wheelUpsilonUpperBlock 100000000 516 20 = 568485152 := wheelUpsilonUpperBlock_step b19 h536
    have b21 : wheelUpsilonUpperBlock 100000000 516 21 = 568485152 := wheelUpsilonUpperBlock_step b20 h537
    have b22 : wheelUpsilonUpperBlock 100000000 516 22 = 568485152 := wheelUpsilonUpperBlock_step b21 h538
    have b23 : wheelUpsilonUpperBlock 100000000 516 23 = 568485152 := wheelUpsilonUpperBlock_step b22 h539
    have b24 : wheelUpsilonUpperBlock 100000000 516 24 = 568485152 := wheelUpsilonUpperBlock_step b23 h540
    have b25 : wheelUpsilonUpperBlock 100000000 516 25 = 668855523 := wheelUpsilonUpperBlock_step b24 h541
    have b26 : wheelUpsilonUpperBlock 100000000 516 26 = 668855523 := wheelUpsilonUpperBlock_step b25 h542
    have b27 : wheelUpsilonUpperBlock 100000000 516 27 = 668855523 := wheelUpsilonUpperBlock_step b26 h543
    have b28 : wheelUpsilonUpperBlock 100000000 516 28 = 668855523 := wheelUpsilonUpperBlock_step b27 h544
    exact b28
  ·
    have h545 : wheelUpsilonUpperTerm 100000000 545 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h546 : wheelUpsilonUpperTerm 100000000 546 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h547 : wheelUpsilonUpperTerm 100000000 547 = 100366301 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h548 : wheelUpsilonUpperTerm 100000000 548 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h549 : wheelUpsilonUpperTerm 100000000 549 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h550 : wheelUpsilonUpperTerm 100000000 550 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h551 : wheelUpsilonUpperTerm 100000000 551 = 119047620 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h552 : wheelUpsilonUpperTerm 100000000 552 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h553 : wheelUpsilonUpperTerm 100000000 553 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h554 : wheelUpsilonUpperTerm 100000000 554 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h555 : wheelUpsilonUpperTerm 100000000 555 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h556 : wheelUpsilonUpperTerm 100000000 556 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h557 : wheelUpsilonUpperTerm 100000000 557 = 100359713 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h558 : wheelUpsilonUpperTerm 100000000 558 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h559 : wheelUpsilonUpperTerm 100000000 559 = 122222223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h560 : wheelUpsilonUpperTerm 100000000 560 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h561 : wheelUpsilonUpperTerm 100000000 561 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h562 : wheelUpsilonUpperTerm 100000000 562 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h563 : wheelUpsilonUpperTerm 100000000 563 = 100355872 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h564 : wheelUpsilonUpperTerm 100000000 564 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h565 : wheelUpsilonUpperTerm 100000000 565 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h566 : wheelUpsilonUpperTerm 100000000 566 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h567 : wheelUpsilonUpperTerm 100000000 567 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h568 : wheelUpsilonUpperTerm 100000000 568 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h569 : wheelUpsilonUpperTerm 100000000 569 = 100352113 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h570 : wheelUpsilonUpperTerm 100000000 570 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h571 : wheelUpsilonUpperTerm 100000000 571 = 100350878 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h572 : wheelUpsilonUpperTerm 100000000 572 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h573 : wheelUpsilonUpperTerm 100000000 573 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h574 : wheelUpsilonUpperTerm 100000000 574 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h575 : wheelUpsilonUpperTerm 100000000 575 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h576 : wheelUpsilonUpperTerm 100000000 576 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 544 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 544 1 = 0 := wheelUpsilonUpperBlock_step b0 h545
    have b2 : wheelUpsilonUpperBlock 100000000 544 2 = 0 := wheelUpsilonUpperBlock_step b1 h546
    have b3 : wheelUpsilonUpperBlock 100000000 544 3 = 100366301 := wheelUpsilonUpperBlock_step b2 h547
    have b4 : wheelUpsilonUpperBlock 100000000 544 4 = 100366301 := wheelUpsilonUpperBlock_step b3 h548
    have b5 : wheelUpsilonUpperBlock 100000000 544 5 = 100366301 := wheelUpsilonUpperBlock_step b4 h549
    have b6 : wheelUpsilonUpperBlock 100000000 544 6 = 100366301 := wheelUpsilonUpperBlock_step b5 h550
    have b7 : wheelUpsilonUpperBlock 100000000 544 7 = 219413921 := wheelUpsilonUpperBlock_step b6 h551
    have b8 : wheelUpsilonUpperBlock 100000000 544 8 = 219413921 := wheelUpsilonUpperBlock_step b7 h552
    have b9 : wheelUpsilonUpperBlock 100000000 544 9 = 219413921 := wheelUpsilonUpperBlock_step b8 h553
    have b10 : wheelUpsilonUpperBlock 100000000 544 10 = 219413921 := wheelUpsilonUpperBlock_step b9 h554
    have b11 : wheelUpsilonUpperBlock 100000000 544 11 = 219413921 := wheelUpsilonUpperBlock_step b10 h555
    have b12 : wheelUpsilonUpperBlock 100000000 544 12 = 219413921 := wheelUpsilonUpperBlock_step b11 h556
    have b13 : wheelUpsilonUpperBlock 100000000 544 13 = 319773634 := wheelUpsilonUpperBlock_step b12 h557
    have b14 : wheelUpsilonUpperBlock 100000000 544 14 = 319773634 := wheelUpsilonUpperBlock_step b13 h558
    have b15 : wheelUpsilonUpperBlock 100000000 544 15 = 441995857 := wheelUpsilonUpperBlock_step b14 h559
    have b16 : wheelUpsilonUpperBlock 100000000 544 16 = 441995857 := wheelUpsilonUpperBlock_step b15 h560
    have b17 : wheelUpsilonUpperBlock 100000000 544 17 = 441995857 := wheelUpsilonUpperBlock_step b16 h561
    have b18 : wheelUpsilonUpperBlock 100000000 544 18 = 441995857 := wheelUpsilonUpperBlock_step b17 h562
    have b19 : wheelUpsilonUpperBlock 100000000 544 19 = 542351729 := wheelUpsilonUpperBlock_step b18 h563
    have b20 : wheelUpsilonUpperBlock 100000000 544 20 = 542351729 := wheelUpsilonUpperBlock_step b19 h564
    have b21 : wheelUpsilonUpperBlock 100000000 544 21 = 542351729 := wheelUpsilonUpperBlock_step b20 h565
    have b22 : wheelUpsilonUpperBlock 100000000 544 22 = 542351729 := wheelUpsilonUpperBlock_step b21 h566
    have b23 : wheelUpsilonUpperBlock 100000000 544 23 = 542351729 := wheelUpsilonUpperBlock_step b22 h567
    have b24 : wheelUpsilonUpperBlock 100000000 544 24 = 542351729 := wheelUpsilonUpperBlock_step b23 h568
    have b25 : wheelUpsilonUpperBlock 100000000 544 25 = 642703842 := wheelUpsilonUpperBlock_step b24 h569
    have b26 : wheelUpsilonUpperBlock 100000000 544 26 = 642703842 := wheelUpsilonUpperBlock_step b25 h570
    have b27 : wheelUpsilonUpperBlock 100000000 544 27 = 743054720 := wheelUpsilonUpperBlock_step b26 h571
    have b28 : wheelUpsilonUpperBlock 100000000 544 28 = 743054720 := wheelUpsilonUpperBlock_step b27 h572
    have b29 : wheelUpsilonUpperBlock 100000000 544 29 = 743054720 := wheelUpsilonUpperBlock_step b28 h573
    have b30 : wheelUpsilonUpperBlock 100000000 544 30 = 743054720 := wheelUpsilonUpperBlock_step b29 h574
    have b31 : wheelUpsilonUpperBlock 100000000 544 31 = 743054720 := wheelUpsilonUpperBlock_step b30 h575
    have b32 : wheelUpsilonUpperBlock 100000000 544 32 = 743054720 := wheelUpsilonUpperBlock_step b31 h576
    exact b32
  ·
    have h577 : wheelUpsilonUpperTerm 100000000 577 = 100347223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h578 : wheelUpsilonUpperTerm 100000000 578 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h579 : wheelUpsilonUpperTerm 100000000 579 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h580 : wheelUpsilonUpperTerm 100000000 580 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h581 : wheelUpsilonUpperTerm 100000000 581 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h582 : wheelUpsilonUpperTerm 100000000 582 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h583 : wheelUpsilonUpperTerm 100000000 583 = 124615385 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h584 : wheelUpsilonUpperTerm 100000000 584 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h585 : wheelUpsilonUpperTerm 100000000 585 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h586 : wheelUpsilonUpperTerm 100000000 586 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h587 : wheelUpsilonUpperTerm 100000000 587 = 100341297 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h588 : wheelUpsilonUpperTerm 100000000 588 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h589 : wheelUpsilonUpperTerm 100000000 589 = 118518519 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h590 : wheelUpsilonUpperTerm 100000000 590 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h591 : wheelUpsilonUpperTerm 100000000 591 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h592 : wheelUpsilonUpperTerm 100000000 592 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h593 : wheelUpsilonUpperTerm 100000000 593 = 100337838 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h594 : wheelUpsilonUpperTerm 100000000 594 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h595 : wheelUpsilonUpperTerm 100000000 595 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h596 : wheelUpsilonUpperTerm 100000000 596 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h597 : wheelUpsilonUpperTerm 100000000 597 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h598 : wheelUpsilonUpperTerm 100000000 598 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h599 : wheelUpsilonUpperTerm 100000000 599 = 100334449 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h600 : wheelUpsilonUpperTerm 100000000 600 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h601 : wheelUpsilonUpperTerm 100000000 601 = 100333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h602 : wheelUpsilonUpperTerm 100000000 602 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h603 : wheelUpsilonUpperTerm 100000000 603 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h604 : wheelUpsilonUpperTerm 100000000 604 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h605 : wheelUpsilonUpperTerm 100000000 605 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h606 : wheelUpsilonUpperTerm 100000000 606 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h607 : wheelUpsilonUpperTerm 100000000 607 = 100330034 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h608 : wheelUpsilonUpperTerm 100000000 608 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 576 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 576 1 = 100347223 := wheelUpsilonUpperBlock_step b0 h577
    have b2 : wheelUpsilonUpperBlock 100000000 576 2 = 100347223 := wheelUpsilonUpperBlock_step b1 h578
    have b3 : wheelUpsilonUpperBlock 100000000 576 3 = 100347223 := wheelUpsilonUpperBlock_step b2 h579
    have b4 : wheelUpsilonUpperBlock 100000000 576 4 = 100347223 := wheelUpsilonUpperBlock_step b3 h580
    have b5 : wheelUpsilonUpperBlock 100000000 576 5 = 100347223 := wheelUpsilonUpperBlock_step b4 h581
    have b6 : wheelUpsilonUpperBlock 100000000 576 6 = 100347223 := wheelUpsilonUpperBlock_step b5 h582
    have b7 : wheelUpsilonUpperBlock 100000000 576 7 = 224962608 := wheelUpsilonUpperBlock_step b6 h583
    have b8 : wheelUpsilonUpperBlock 100000000 576 8 = 224962608 := wheelUpsilonUpperBlock_step b7 h584
    have b9 : wheelUpsilonUpperBlock 100000000 576 9 = 224962608 := wheelUpsilonUpperBlock_step b8 h585
    have b10 : wheelUpsilonUpperBlock 100000000 576 10 = 224962608 := wheelUpsilonUpperBlock_step b9 h586
    have b11 : wheelUpsilonUpperBlock 100000000 576 11 = 325303905 := wheelUpsilonUpperBlock_step b10 h587
    have b12 : wheelUpsilonUpperBlock 100000000 576 12 = 325303905 := wheelUpsilonUpperBlock_step b11 h588
    have b13 : wheelUpsilonUpperBlock 100000000 576 13 = 443822424 := wheelUpsilonUpperBlock_step b12 h589
    have b14 : wheelUpsilonUpperBlock 100000000 576 14 = 443822424 := wheelUpsilonUpperBlock_step b13 h590
    have b15 : wheelUpsilonUpperBlock 100000000 576 15 = 443822424 := wheelUpsilonUpperBlock_step b14 h591
    have b16 : wheelUpsilonUpperBlock 100000000 576 16 = 443822424 := wheelUpsilonUpperBlock_step b15 h592
    have b17 : wheelUpsilonUpperBlock 100000000 576 17 = 544160262 := wheelUpsilonUpperBlock_step b16 h593
    have b18 : wheelUpsilonUpperBlock 100000000 576 18 = 544160262 := wheelUpsilonUpperBlock_step b17 h594
    have b19 : wheelUpsilonUpperBlock 100000000 576 19 = 544160262 := wheelUpsilonUpperBlock_step b18 h595
    have b20 : wheelUpsilonUpperBlock 100000000 576 20 = 544160262 := wheelUpsilonUpperBlock_step b19 h596
    have b21 : wheelUpsilonUpperBlock 100000000 576 21 = 544160262 := wheelUpsilonUpperBlock_step b20 h597
    have b22 : wheelUpsilonUpperBlock 100000000 576 22 = 544160262 := wheelUpsilonUpperBlock_step b21 h598
    have b23 : wheelUpsilonUpperBlock 100000000 576 23 = 644494711 := wheelUpsilonUpperBlock_step b22 h599
    have b24 : wheelUpsilonUpperBlock 100000000 576 24 = 644494711 := wheelUpsilonUpperBlock_step b23 h600
    have b25 : wheelUpsilonUpperBlock 100000000 576 25 = 744828045 := wheelUpsilonUpperBlock_step b24 h601
    have b26 : wheelUpsilonUpperBlock 100000000 576 26 = 744828045 := wheelUpsilonUpperBlock_step b25 h602
    have b27 : wheelUpsilonUpperBlock 100000000 576 27 = 744828045 := wheelUpsilonUpperBlock_step b26 h603
    have b28 : wheelUpsilonUpperBlock 100000000 576 28 = 744828045 := wheelUpsilonUpperBlock_step b27 h604
    have b29 : wheelUpsilonUpperBlock 100000000 576 29 = 744828045 := wheelUpsilonUpperBlock_step b28 h605
    have b30 : wheelUpsilonUpperBlock 100000000 576 30 = 744828045 := wheelUpsilonUpperBlock_step b29 h606
    have b31 : wheelUpsilonUpperBlock 100000000 576 31 = 845158079 := wheelUpsilonUpperBlock_step b30 h607
    have b32 : wheelUpsilonUpperBlock 100000000 576 32 = 845158079 := wheelUpsilonUpperBlock_step b31 h608
    exact b32
  ·
    have h609 : wheelUpsilonUpperTerm 100000000 609 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h610 : wheelUpsilonUpperTerm 100000000 610 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h611 : wheelUpsilonUpperTerm 100000000 611 = 121739131 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h612 : wheelUpsilonUpperTerm 100000000 612 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h613 : wheelUpsilonUpperTerm 100000000 613 = 100326798 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h614 : wheelUpsilonUpperTerm 100000000 614 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h615 : wheelUpsilonUpperTerm 100000000 615 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h616 : wheelUpsilonUpperTerm 100000000 616 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h617 : wheelUpsilonUpperTerm 100000000 617 = 100324676 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h618 : wheelUpsilonUpperTerm 100000000 618 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h619 : wheelUpsilonUpperTerm 100000000 619 = 100323625 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h620 : wheelUpsilonUpperTerm 100000000 620 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h621 : wheelUpsilonUpperTerm 100000000 621 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h622 : wheelUpsilonUpperTerm 100000000 622 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h623 : wheelUpsilonUpperTerm 100000000 623 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h624 : wheelUpsilonUpperTerm 100000000 624 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h625 : wheelUpsilonUpperTerm 100000000 625 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h626 : wheelUpsilonUpperTerm 100000000 626 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h627 : wheelUpsilonUpperTerm 100000000 627 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h628 : wheelUpsilonUpperTerm 100000000 628 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h629 : wheelUpsilonUpperTerm 100000000 629 = 118750001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h630 : wheelUpsilonUpperTerm 100000000 630 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h631 : wheelUpsilonUpperTerm 100000000 631 = 100317461 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h632 : wheelUpsilonUpperTerm 100000000 632 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h633 : wheelUpsilonUpperTerm 100000000 633 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h634 : wheelUpsilonUpperTerm 100000000 634 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h635 : wheelUpsilonUpperTerm 100000000 635 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h636 : wheelUpsilonUpperTerm 100000000 636 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h637 : wheelUpsilonUpperTerm 100000000 637 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h638 : wheelUpsilonUpperTerm 100000000 638 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h639 : wheelUpsilonUpperTerm 100000000 639 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h640 : wheelUpsilonUpperTerm 100000000 640 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 608 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 608 1 = 0 := wheelUpsilonUpperBlock_step b0 h609
    have b2 : wheelUpsilonUpperBlock 100000000 608 2 = 0 := wheelUpsilonUpperBlock_step b1 h610
    have b3 : wheelUpsilonUpperBlock 100000000 608 3 = 121739131 := wheelUpsilonUpperBlock_step b2 h611
    have b4 : wheelUpsilonUpperBlock 100000000 608 4 = 121739131 := wheelUpsilonUpperBlock_step b3 h612
    have b5 : wheelUpsilonUpperBlock 100000000 608 5 = 222065929 := wheelUpsilonUpperBlock_step b4 h613
    have b6 : wheelUpsilonUpperBlock 100000000 608 6 = 222065929 := wheelUpsilonUpperBlock_step b5 h614
    have b7 : wheelUpsilonUpperBlock 100000000 608 7 = 222065929 := wheelUpsilonUpperBlock_step b6 h615
    have b8 : wheelUpsilonUpperBlock 100000000 608 8 = 222065929 := wheelUpsilonUpperBlock_step b7 h616
    have b9 : wheelUpsilonUpperBlock 100000000 608 9 = 322390605 := wheelUpsilonUpperBlock_step b8 h617
    have b10 : wheelUpsilonUpperBlock 100000000 608 10 = 322390605 := wheelUpsilonUpperBlock_step b9 h618
    have b11 : wheelUpsilonUpperBlock 100000000 608 11 = 422714230 := wheelUpsilonUpperBlock_step b10 h619
    have b12 : wheelUpsilonUpperBlock 100000000 608 12 = 422714230 := wheelUpsilonUpperBlock_step b11 h620
    have b13 : wheelUpsilonUpperBlock 100000000 608 13 = 422714230 := wheelUpsilonUpperBlock_step b12 h621
    have b14 : wheelUpsilonUpperBlock 100000000 608 14 = 422714230 := wheelUpsilonUpperBlock_step b13 h622
    have b15 : wheelUpsilonUpperBlock 100000000 608 15 = 422714230 := wheelUpsilonUpperBlock_step b14 h623
    have b16 : wheelUpsilonUpperBlock 100000000 608 16 = 422714230 := wheelUpsilonUpperBlock_step b15 h624
    have b17 : wheelUpsilonUpperBlock 100000000 608 17 = 422714230 := wheelUpsilonUpperBlock_step b16 h625
    have b18 : wheelUpsilonUpperBlock 100000000 608 18 = 422714230 := wheelUpsilonUpperBlock_step b17 h626
    have b19 : wheelUpsilonUpperBlock 100000000 608 19 = 422714230 := wheelUpsilonUpperBlock_step b18 h627
    have b20 : wheelUpsilonUpperBlock 100000000 608 20 = 422714230 := wheelUpsilonUpperBlock_step b19 h628
    have b21 : wheelUpsilonUpperBlock 100000000 608 21 = 541464231 := wheelUpsilonUpperBlock_step b20 h629
    have b22 : wheelUpsilonUpperBlock 100000000 608 22 = 541464231 := wheelUpsilonUpperBlock_step b21 h630
    have b23 : wheelUpsilonUpperBlock 100000000 608 23 = 641781692 := wheelUpsilonUpperBlock_step b22 h631
    have b24 : wheelUpsilonUpperBlock 100000000 608 24 = 641781692 := wheelUpsilonUpperBlock_step b23 h632
    have b25 : wheelUpsilonUpperBlock 100000000 608 25 = 641781692 := wheelUpsilonUpperBlock_step b24 h633
    have b26 : wheelUpsilonUpperBlock 100000000 608 26 = 641781692 := wheelUpsilonUpperBlock_step b25 h634
    have b27 : wheelUpsilonUpperBlock 100000000 608 27 = 641781692 := wheelUpsilonUpperBlock_step b26 h635
    have b28 : wheelUpsilonUpperBlock 100000000 608 28 = 641781692 := wheelUpsilonUpperBlock_step b27 h636
    have b29 : wheelUpsilonUpperBlock 100000000 608 29 = 641781692 := wheelUpsilonUpperBlock_step b28 h637
    have b30 : wheelUpsilonUpperBlock 100000000 608 30 = 641781692 := wheelUpsilonUpperBlock_step b29 h638
    have b31 : wheelUpsilonUpperBlock 100000000 608 31 = 641781692 := wheelUpsilonUpperBlock_step b30 h639
    have b32 : wheelUpsilonUpperBlock 100000000 608 32 = 641781692 := wheelUpsilonUpperBlock_step b31 h640
    exact b32
  ·
    have h641 : wheelUpsilonUpperTerm 100000000 641 = 100312501 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h642 : wheelUpsilonUpperTerm 100000000 642 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h643 : wheelUpsilonUpperTerm 100000000 643 = 100311527 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h644 : wheelUpsilonUpperTerm 100000000 644 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h645 : wheelUpsilonUpperTerm 100000000 645 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h646 : wheelUpsilonUpperTerm 100000000 646 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h647 : wheelUpsilonUpperTerm 100000000 647 = 100309598 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h648 : wheelUpsilonUpperTerm 100000000 648 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h649 : wheelUpsilonUpperTerm 100000000 649 = 124137932 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h650 : wheelUpsilonUpperTerm 100000000 650 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h651 : wheelUpsilonUpperTerm 100000000 651 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h652 : wheelUpsilonUpperTerm 100000000 652 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h653 : wheelUpsilonUpperTerm 100000000 653 = 100306749 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h654 : wheelUpsilonUpperTerm 100000000 654 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h655 : wheelUpsilonUpperTerm 100000000 655 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h656 : wheelUpsilonUpperTerm 100000000 656 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h657 : wheelUpsilonUpperTerm 100000000 657 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h658 : wheelUpsilonUpperTerm 100000000 658 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 640 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 640 1 = 100312501 := wheelUpsilonUpperBlock_step b0 h641
    have b2 : wheelUpsilonUpperBlock 100000000 640 2 = 100312501 := wheelUpsilonUpperBlock_step b1 h642
    have b3 : wheelUpsilonUpperBlock 100000000 640 3 = 200624028 := wheelUpsilonUpperBlock_step b2 h643
    have b4 : wheelUpsilonUpperBlock 100000000 640 4 = 200624028 := wheelUpsilonUpperBlock_step b3 h644
    have b5 : wheelUpsilonUpperBlock 100000000 640 5 = 200624028 := wheelUpsilonUpperBlock_step b4 h645
    have b6 : wheelUpsilonUpperBlock 100000000 640 6 = 200624028 := wheelUpsilonUpperBlock_step b5 h646
    have b7 : wheelUpsilonUpperBlock 100000000 640 7 = 300933626 := wheelUpsilonUpperBlock_step b6 h647
    have b8 : wheelUpsilonUpperBlock 100000000 640 8 = 300933626 := wheelUpsilonUpperBlock_step b7 h648
    have b9 : wheelUpsilonUpperBlock 100000000 640 9 = 425071558 := wheelUpsilonUpperBlock_step b8 h649
    have b10 : wheelUpsilonUpperBlock 100000000 640 10 = 425071558 := wheelUpsilonUpperBlock_step b9 h650
    have b11 : wheelUpsilonUpperBlock 100000000 640 11 = 425071558 := wheelUpsilonUpperBlock_step b10 h651
    have b12 : wheelUpsilonUpperBlock 100000000 640 12 = 425071558 := wheelUpsilonUpperBlock_step b11 h652
    have b13 : wheelUpsilonUpperBlock 100000000 640 13 = 525378307 := wheelUpsilonUpperBlock_step b12 h653
    have b14 : wheelUpsilonUpperBlock 100000000 640 14 = 525378307 := wheelUpsilonUpperBlock_step b13 h654
    have b15 : wheelUpsilonUpperBlock 100000000 640 15 = 525378307 := wheelUpsilonUpperBlock_step b14 h655
    have b16 : wheelUpsilonUpperBlock 100000000 640 16 = 525378307 := wheelUpsilonUpperBlock_step b15 h656
    have b17 : wheelUpsilonUpperBlock 100000000 640 17 = 525378307 := wheelUpsilonUpperBlock_step b16 h657
    have b18 : wheelUpsilonUpperBlock 100000000 640 18 = 525378307 := wheelUpsilonUpperBlock_step b17 h658
    exact b18
  ·
    have h659 : wheelUpsilonUpperTerm 100000000 659 = 100303952 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h660 : wheelUpsilonUpperTerm 100000000 660 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h661 : wheelUpsilonUpperTerm 100000000 661 = 100303031 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h662 : wheelUpsilonUpperTerm 100000000 662 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h663 : wheelUpsilonUpperTerm 100000000 663 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h664 : wheelUpsilonUpperTerm 100000000 664 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h665 : wheelUpsilonUpperTerm 100000000 665 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h666 : wheelUpsilonUpperTerm 100000000 666 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h667 : wheelUpsilonUpperTerm 100000000 667 = 116883117 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h668 : wheelUpsilonUpperTerm 100000000 668 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h669 : wheelUpsilonUpperTerm 100000000 669 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h670 : wheelUpsilonUpperTerm 100000000 670 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h671 : wheelUpsilonUpperTerm 100000000 671 = 124000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h672 : wheelUpsilonUpperTerm 100000000 672 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 658 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 658 1 = 100303952 := wheelUpsilonUpperBlock_step b0 h659
    have b2 : wheelUpsilonUpperBlock 100000000 658 2 = 100303952 := wheelUpsilonUpperBlock_step b1 h660
    have b3 : wheelUpsilonUpperBlock 100000000 658 3 = 200606983 := wheelUpsilonUpperBlock_step b2 h661
    have b4 : wheelUpsilonUpperBlock 100000000 658 4 = 200606983 := wheelUpsilonUpperBlock_step b3 h662
    have b5 : wheelUpsilonUpperBlock 100000000 658 5 = 200606983 := wheelUpsilonUpperBlock_step b4 h663
    have b6 : wheelUpsilonUpperBlock 100000000 658 6 = 200606983 := wheelUpsilonUpperBlock_step b5 h664
    have b7 : wheelUpsilonUpperBlock 100000000 658 7 = 200606983 := wheelUpsilonUpperBlock_step b6 h665
    have b8 : wheelUpsilonUpperBlock 100000000 658 8 = 200606983 := wheelUpsilonUpperBlock_step b7 h666
    have b9 : wheelUpsilonUpperBlock 100000000 658 9 = 317490100 := wheelUpsilonUpperBlock_step b8 h667
    have b10 : wheelUpsilonUpperBlock 100000000 658 10 = 317490100 := wheelUpsilonUpperBlock_step b9 h668
    have b11 : wheelUpsilonUpperBlock 100000000 658 11 = 317490100 := wheelUpsilonUpperBlock_step b10 h669
    have b12 : wheelUpsilonUpperBlock 100000000 658 12 = 317490100 := wheelUpsilonUpperBlock_step b11 h670
    have b13 : wheelUpsilonUpperBlock 100000000 658 13 = 441490101 := wheelUpsilonUpperBlock_step b12 h671
    have b14 : wheelUpsilonUpperBlock 100000000 658 14 = 441490101 := wheelUpsilonUpperBlock_step b13 h672
    exact b14

end Subcubic.Wheel210.UpsilonFinite
