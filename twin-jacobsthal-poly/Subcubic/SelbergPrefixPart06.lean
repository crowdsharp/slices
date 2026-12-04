import Subcubic.SelbergPrefixPart04

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_06 :
    selbergScaledBlock 100000000 512 32 = 2533438 ∧
    selbergScaledBlock 100000000 544 1 = 231481 ∧
    selbergScaledBlock 100000000 545 31 = 2649027 ∧
    selbergScaledBlock 100000000 576 32 = 2621286 ∧
    selbergScaledBlock 100000000 608 32 = 2514843 ∧
    selbergScaledBlock 100000000 640 32 = 2909916 ∧
    selbergScaledBlock 100000000 672 32 = 2396620 ∧
    selbergScaledBlock 100000000 704 32 = 2083747 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h513 : selbergScaledTerm 100000000 513 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h514 : selbergScaledTerm 100000000 514 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h515 : selbergScaledTerm 100000000 515 = 245098 := by
      rw [selbergScaledTerm_of_factors _ _ [5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h516 : selbergScaledTerm 100000000 516 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h517 : selbergScaledTerm 100000000 517 = 217391 := by
      rw [selbergScaledTerm_of_factors _ _ [11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h518 : selbergScaledTerm 100000000 518 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h519 : selbergScaledTerm 100000000 519 = 290697 := by
      rw [selbergScaledTerm_of_factors _ _ [3,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h520 : selbergScaledTerm 100000000 520 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h521 : selbergScaledTerm 100000000 521 = 192307 := by
      rw [selbergScaledTerm_of_factors _ _ [521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h522 : selbergScaledTerm 100000000 522 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h523 : selbergScaledTerm 100000000 523 = 191570 := by
      rw [selbergScaledTerm_of_factors _ _ [523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h524 : selbergScaledTerm 100000000 524 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h525 : selbergScaledTerm 100000000 525 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h526 : selbergScaledTerm 100000000 526 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h527 : selbergScaledTerm 100000000 527 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h528 : selbergScaledTerm 100000000 528 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h529 : selbergScaledTerm 100000000 529 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h530 : selbergScaledTerm 100000000 530 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h531 : selbergScaledTerm 100000000 531 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h532 : selbergScaledTerm 100000000 532 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h533 : selbergScaledTerm 100000000 533 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h534 : selbergScaledTerm 100000000 534 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h535 : selbergScaledTerm 100000000 535 = 235849 := by
      rw [selbergScaledTerm_of_factors _ _ [5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h536 : selbergScaledTerm 100000000 536 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h537 : selbergScaledTerm 100000000 537 = 280898 := by
      rw [selbergScaledTerm_of_factors _ _ [3,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h538 : selbergScaledTerm 100000000 538 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h539 : selbergScaledTerm 100000000 539 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h540 : selbergScaledTerm 100000000 540 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h541 : selbergScaledTerm 100000000 541 = 185185 := by
      rw [selbergScaledTerm_of_factors _ _ [541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h542 : selbergScaledTerm 100000000 542 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h543 : selbergScaledTerm 100000000 543 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [3,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h544 : selbergScaledTerm 100000000 544 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 512 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 512 1 = 0 := selbergScaledBlock_step b0 h513
    have b2 : selbergScaledBlock 100000000 512 2 = 0 := selbergScaledBlock_step b1 h514
    have b3 : selbergScaledBlock 100000000 512 3 = 245098 := selbergScaledBlock_step b2 h515
    have b4 : selbergScaledBlock 100000000 512 4 = 245098 := selbergScaledBlock_step b3 h516
    have b5 : selbergScaledBlock 100000000 512 5 = 462489 := selbergScaledBlock_step b4 h517
    have b6 : selbergScaledBlock 100000000 512 6 = 462489 := selbergScaledBlock_step b5 h518
    have b7 : selbergScaledBlock 100000000 512 7 = 753186 := selbergScaledBlock_step b6 h519
    have b8 : selbergScaledBlock 100000000 512 8 = 753186 := selbergScaledBlock_step b7 h520
    have b9 : selbergScaledBlock 100000000 512 9 = 945493 := selbergScaledBlock_step b8 h521
    have b10 : selbergScaledBlock 100000000 512 10 = 945493 := selbergScaledBlock_step b9 h522
    have b11 : selbergScaledBlock 100000000 512 11 = 1137063 := selbergScaledBlock_step b10 h523
    have b12 : selbergScaledBlock 100000000 512 12 = 1137063 := selbergScaledBlock_step b11 h524
    have b13 : selbergScaledBlock 100000000 512 13 = 1137063 := selbergScaledBlock_step b12 h525
    have b14 : selbergScaledBlock 100000000 512 14 = 1137063 := selbergScaledBlock_step b13 h526
    have b15 : selbergScaledBlock 100000000 512 15 = 1345396 := selbergScaledBlock_step b14 h527
    have b16 : selbergScaledBlock 100000000 512 16 = 1345396 := selbergScaledBlock_step b15 h528
    have b17 : selbergScaledBlock 100000000 512 17 = 1345396 := selbergScaledBlock_step b16 h529
    have b18 : selbergScaledBlock 100000000 512 18 = 1345396 := selbergScaledBlock_step b17 h530
    have b19 : selbergScaledBlock 100000000 512 19 = 1345396 := selbergScaledBlock_step b18 h531
    have b20 : selbergScaledBlock 100000000 512 20 = 1345396 := selbergScaledBlock_step b19 h532
    have b21 : selbergScaledBlock 100000000 512 21 = 1553729 := selbergScaledBlock_step b20 h533
    have b22 : selbergScaledBlock 100000000 512 22 = 1553729 := selbergScaledBlock_step b21 h534
    have b23 : selbergScaledBlock 100000000 512 23 = 1789578 := selbergScaledBlock_step b22 h535
    have b24 : selbergScaledBlock 100000000 512 24 = 1789578 := selbergScaledBlock_step b23 h536
    have b25 : selbergScaledBlock 100000000 512 25 = 2070476 := selbergScaledBlock_step b24 h537
    have b26 : selbergScaledBlock 100000000 512 26 = 2070476 := selbergScaledBlock_step b25 h538
    have b27 : selbergScaledBlock 100000000 512 27 = 2070476 := selbergScaledBlock_step b26 h539
    have b28 : selbergScaledBlock 100000000 512 28 = 2070476 := selbergScaledBlock_step b27 h540
    have b29 : selbergScaledBlock 100000000 512 29 = 2255661 := selbergScaledBlock_step b28 h541
    have b30 : selbergScaledBlock 100000000 512 30 = 2255661 := selbergScaledBlock_step b29 h542
    have b31 : selbergScaledBlock 100000000 512 31 = 2533438 := selbergScaledBlock_step b30 h543
    have b32 : selbergScaledBlock 100000000 512 32 = 2533438 := selbergScaledBlock_step b31 h544
    exact b32
  ·
    have h545 : selbergScaledTerm 100000000 545 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 544 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 544 1 = 231481 := selbergScaledBlock_step b0 h545
    exact b1
  ·
    have h546 : selbergScaledTerm 100000000 546 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h547 : selbergScaledTerm 100000000 547 = 183150 := by
      rw [selbergScaledTerm_of_factors _ _ [547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h548 : selbergScaledTerm 100000000 548 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h549 : selbergScaledTerm 100000000 549 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h550 : selbergScaledTerm 100000000 550 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h551 : selbergScaledTerm 100000000 551 = 198412 := by
      rw [selbergScaledTerm_of_factors _ _ [19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h552 : selbergScaledTerm 100000000 552 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h553 : selbergScaledTerm 100000000 553 = 213675 := by
      rw [selbergScaledTerm_of_factors _ _ [7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h554 : selbergScaledTerm 100000000 554 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h555 : selbergScaledTerm 100000000 555 = 347222 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h556 : selbergScaledTerm 100000000 556 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h557 : selbergScaledTerm 100000000 557 = 179856 := by
      rw [selbergScaledTerm_of_factors _ _ [557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h558 : selbergScaledTerm 100000000 558 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h559 : selbergScaledTerm 100000000 559 = 198412 := by
      rw [selbergScaledTerm_of_factors _ _ [13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h560 : selbergScaledTerm 100000000 560 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h561 : selbergScaledTerm 100000000 561 = 312500 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h562 : selbergScaledTerm 100000000 562 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h563 : selbergScaledTerm 100000000 563 = 177935 := by
      rw [selbergScaledTerm_of_factors _ _ [563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h564 : selbergScaledTerm 100000000 564 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h565 : selbergScaledTerm 100000000 565 = 223214 := by
      rw [selbergScaledTerm_of_factors _ _ [5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h566 : selbergScaledTerm 100000000 566 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h567 : selbergScaledTerm 100000000 567 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h568 : selbergScaledTerm 100000000 568 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h569 : selbergScaledTerm 100000000 569 = 176056 := by
      rw [selbergScaledTerm_of_factors _ _ [569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h570 : selbergScaledTerm 100000000 570 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h571 : selbergScaledTerm 100000000 571 = 175438 := by
      rw [selbergScaledTerm_of_factors _ _ [571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h572 : selbergScaledTerm 100000000 572 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h573 : selbergScaledTerm 100000000 573 = 263157 := by
      rw [selbergScaledTerm_of_factors _ _ [3,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h574 : selbergScaledTerm 100000000 574 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h575 : selbergScaledTerm 100000000 575 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h576 : selbergScaledTerm 100000000 576 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 545 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 545 1 = 0 := selbergScaledBlock_step b0 h546
    have b2 : selbergScaledBlock 100000000 545 2 = 183150 := selbergScaledBlock_step b1 h547
    have b3 : selbergScaledBlock 100000000 545 3 = 183150 := selbergScaledBlock_step b2 h548
    have b4 : selbergScaledBlock 100000000 545 4 = 183150 := selbergScaledBlock_step b3 h549
    have b5 : selbergScaledBlock 100000000 545 5 = 183150 := selbergScaledBlock_step b4 h550
    have b6 : selbergScaledBlock 100000000 545 6 = 381562 := selbergScaledBlock_step b5 h551
    have b7 : selbergScaledBlock 100000000 545 7 = 381562 := selbergScaledBlock_step b6 h552
    have b8 : selbergScaledBlock 100000000 545 8 = 595237 := selbergScaledBlock_step b7 h553
    have b9 : selbergScaledBlock 100000000 545 9 = 595237 := selbergScaledBlock_step b8 h554
    have b10 : selbergScaledBlock 100000000 545 10 = 942459 := selbergScaledBlock_step b9 h555
    have b11 : selbergScaledBlock 100000000 545 11 = 942459 := selbergScaledBlock_step b10 h556
    have b12 : selbergScaledBlock 100000000 545 12 = 1122315 := selbergScaledBlock_step b11 h557
    have b13 : selbergScaledBlock 100000000 545 13 = 1122315 := selbergScaledBlock_step b12 h558
    have b14 : selbergScaledBlock 100000000 545 14 = 1320727 := selbergScaledBlock_step b13 h559
    have b15 : selbergScaledBlock 100000000 545 15 = 1320727 := selbergScaledBlock_step b14 h560
    have b16 : selbergScaledBlock 100000000 545 16 = 1633227 := selbergScaledBlock_step b15 h561
    have b17 : selbergScaledBlock 100000000 545 17 = 1633227 := selbergScaledBlock_step b16 h562
    have b18 : selbergScaledBlock 100000000 545 18 = 1811162 := selbergScaledBlock_step b17 h563
    have b19 : selbergScaledBlock 100000000 545 19 = 1811162 := selbergScaledBlock_step b18 h564
    have b20 : selbergScaledBlock 100000000 545 20 = 2034376 := selbergScaledBlock_step b19 h565
    have b21 : selbergScaledBlock 100000000 545 21 = 2034376 := selbergScaledBlock_step b20 h566
    have b22 : selbergScaledBlock 100000000 545 22 = 2034376 := selbergScaledBlock_step b21 h567
    have b23 : selbergScaledBlock 100000000 545 23 = 2034376 := selbergScaledBlock_step b22 h568
    have b24 : selbergScaledBlock 100000000 545 24 = 2210432 := selbergScaledBlock_step b23 h569
    have b25 : selbergScaledBlock 100000000 545 25 = 2210432 := selbergScaledBlock_step b24 h570
    have b26 : selbergScaledBlock 100000000 545 26 = 2385870 := selbergScaledBlock_step b25 h571
    have b27 : selbergScaledBlock 100000000 545 27 = 2385870 := selbergScaledBlock_step b26 h572
    have b28 : selbergScaledBlock 100000000 545 28 = 2649027 := selbergScaledBlock_step b27 h573
    have b29 : selbergScaledBlock 100000000 545 29 = 2649027 := selbergScaledBlock_step b28 h574
    have b30 : selbergScaledBlock 100000000 545 30 = 2649027 := selbergScaledBlock_step b29 h575
    have b31 : selbergScaledBlock 100000000 545 31 = 2649027 := selbergScaledBlock_step b30 h576
    exact b31
  ·
    have h577 : selbergScaledTerm 100000000 577 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h578 : selbergScaledTerm 100000000 578 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h579 : selbergScaledTerm 100000000 579 = 260416 := by
      rw [selbergScaledTerm_of_factors _ _ [3,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h580 : selbergScaledTerm 100000000 580 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h581 : selbergScaledTerm 100000000 581 = 203252 := by
      rw [selbergScaledTerm_of_factors _ _ [7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h582 : selbergScaledTerm 100000000 582 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h583 : selbergScaledTerm 100000000 583 = 192307 := by
      rw [selbergScaledTerm_of_factors _ _ [11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h584 : selbergScaledTerm 100000000 584 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h585 : selbergScaledTerm 100000000 585 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h586 : selbergScaledTerm 100000000 586 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h587 : selbergScaledTerm 100000000 587 = 170648 := by
      rw [selbergScaledTerm_of_factors _ _ [587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h588 : selbergScaledTerm 100000000 588 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h589 : selbergScaledTerm 100000000 589 = 185185 := by
      rw [selbergScaledTerm_of_factors _ _ [19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h590 : selbergScaledTerm 100000000 590 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h591 : selbergScaledTerm 100000000 591 = 255102 := by
      rw [selbergScaledTerm_of_factors _ _ [3,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h592 : selbergScaledTerm 100000000 592 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h593 : selbergScaledTerm 100000000 593 = 168918 := by
      rw [selbergScaledTerm_of_factors _ _ [593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h594 : selbergScaledTerm 100000000 594 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h595 : selbergScaledTerm 100000000 595 = 260416 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h596 : selbergScaledTerm 100000000 596 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h597 : selbergScaledTerm 100000000 597 = 252525 := by
      rw [selbergScaledTerm_of_factors _ _ [3,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h598 : selbergScaledTerm 100000000 598 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h599 : selbergScaledTerm 100000000 599 = 167224 := by
      rw [selbergScaledTerm_of_factors _ _ [599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h600 : selbergScaledTerm 100000000 600 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h601 : selbergScaledTerm 100000000 601 = 166666 := by
      rw [selbergScaledTerm_of_factors _ _ [601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h602 : selbergScaledTerm 100000000 602 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h603 : selbergScaledTerm 100000000 603 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h604 : selbergScaledTerm 100000000 604 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h605 : selbergScaledTerm 100000000 605 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h606 : selbergScaledTerm 100000000 606 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h607 : selbergScaledTerm 100000000 607 = 165016 := by
      rw [selbergScaledTerm_of_factors _ _ [607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h608 : selbergScaledTerm 100000000 608 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 576 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 576 1 = 173611 := selbergScaledBlock_step b0 h577
    have b2 : selbergScaledBlock 100000000 576 2 = 173611 := selbergScaledBlock_step b1 h578
    have b3 : selbergScaledBlock 100000000 576 3 = 434027 := selbergScaledBlock_step b2 h579
    have b4 : selbergScaledBlock 100000000 576 4 = 434027 := selbergScaledBlock_step b3 h580
    have b5 : selbergScaledBlock 100000000 576 5 = 637279 := selbergScaledBlock_step b4 h581
    have b6 : selbergScaledBlock 100000000 576 6 = 637279 := selbergScaledBlock_step b5 h582
    have b7 : selbergScaledBlock 100000000 576 7 = 829586 := selbergScaledBlock_step b6 h583
    have b8 : selbergScaledBlock 100000000 576 8 = 829586 := selbergScaledBlock_step b7 h584
    have b9 : selbergScaledBlock 100000000 576 9 = 829586 := selbergScaledBlock_step b8 h585
    have b10 : selbergScaledBlock 100000000 576 10 = 829586 := selbergScaledBlock_step b9 h586
    have b11 : selbergScaledBlock 100000000 576 11 = 1000234 := selbergScaledBlock_step b10 h587
    have b12 : selbergScaledBlock 100000000 576 12 = 1000234 := selbergScaledBlock_step b11 h588
    have b13 : selbergScaledBlock 100000000 576 13 = 1185419 := selbergScaledBlock_step b12 h589
    have b14 : selbergScaledBlock 100000000 576 14 = 1185419 := selbergScaledBlock_step b13 h590
    have b15 : selbergScaledBlock 100000000 576 15 = 1440521 := selbergScaledBlock_step b14 h591
    have b16 : selbergScaledBlock 100000000 576 16 = 1440521 := selbergScaledBlock_step b15 h592
    have b17 : selbergScaledBlock 100000000 576 17 = 1609439 := selbergScaledBlock_step b16 h593
    have b18 : selbergScaledBlock 100000000 576 18 = 1609439 := selbergScaledBlock_step b17 h594
    have b19 : selbergScaledBlock 100000000 576 19 = 1869855 := selbergScaledBlock_step b18 h595
    have b20 : selbergScaledBlock 100000000 576 20 = 1869855 := selbergScaledBlock_step b19 h596
    have b21 : selbergScaledBlock 100000000 576 21 = 2122380 := selbergScaledBlock_step b20 h597
    have b22 : selbergScaledBlock 100000000 576 22 = 2122380 := selbergScaledBlock_step b21 h598
    have b23 : selbergScaledBlock 100000000 576 23 = 2289604 := selbergScaledBlock_step b22 h599
    have b24 : selbergScaledBlock 100000000 576 24 = 2289604 := selbergScaledBlock_step b23 h600
    have b25 : selbergScaledBlock 100000000 576 25 = 2456270 := selbergScaledBlock_step b24 h601
    have b26 : selbergScaledBlock 100000000 576 26 = 2456270 := selbergScaledBlock_step b25 h602
    have b27 : selbergScaledBlock 100000000 576 27 = 2456270 := selbergScaledBlock_step b26 h603
    have b28 : selbergScaledBlock 100000000 576 28 = 2456270 := selbergScaledBlock_step b27 h604
    have b29 : selbergScaledBlock 100000000 576 29 = 2456270 := selbergScaledBlock_step b28 h605
    have b30 : selbergScaledBlock 100000000 576 30 = 2456270 := selbergScaledBlock_step b29 h606
    have b31 : selbergScaledBlock 100000000 576 31 = 2621286 := selbergScaledBlock_step b30 h607
    have b32 : selbergScaledBlock 100000000 576 32 = 2621286 := selbergScaledBlock_step b31 h608
    exact b32
  ·
    have h609 : selbergScaledTerm 100000000 609 = 297619 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h610 : selbergScaledTerm 100000000 610 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h611 : selbergScaledTerm 100000000 611 = 181159 := by
      rw [selbergScaledTerm_of_factors _ _ [13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h612 : selbergScaledTerm 100000000 612 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h613 : selbergScaledTerm 100000000 613 = 163398 := by
      rw [selbergScaledTerm_of_factors _ _ [613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h614 : selbergScaledTerm 100000000 614 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h615 : selbergScaledTerm 100000000 615 = 312500 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h616 : selbergScaledTerm 100000000 616 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h617 : selbergScaledTerm 100000000 617 = 162337 := by
      rw [selbergScaledTerm_of_factors _ _ [617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h618 : selbergScaledTerm 100000000 618 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h619 : selbergScaledTerm 100000000 619 = 161812 := by
      rw [selbergScaledTerm_of_factors _ _ [619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h620 : selbergScaledTerm 100000000 620 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h621 : selbergScaledTerm 100000000 621 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h622 : selbergScaledTerm 100000000 622 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h623 : selbergScaledTerm 100000000 623 = 189393 := by
      rw [selbergScaledTerm_of_factors _ _ [7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h624 : selbergScaledTerm 100000000 624 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h625 : selbergScaledTerm 100000000 625 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h626 : selbergScaledTerm 100000000 626 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h627 : selbergScaledTerm 100000000 627 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h628 : selbergScaledTerm 100000000 628 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h629 : selbergScaledTerm 100000000 629 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h630 : selbergScaledTerm 100000000 630 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h631 : selbergScaledTerm 100000000 631 = 158730 := by
      rw [selbergScaledTerm_of_factors _ _ [631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h632 : selbergScaledTerm 100000000 632 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h633 : selbergScaledTerm 100000000 633 = 238095 := by
      rw [selbergScaledTerm_of_factors _ _ [3,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h634 : selbergScaledTerm 100000000 634 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h635 : selbergScaledTerm 100000000 635 = 198412 := by
      rw [selbergScaledTerm_of_factors _ _ [5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h636 : selbergScaledTerm 100000000 636 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h637 : selbergScaledTerm 100000000 637 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h638 : selbergScaledTerm 100000000 638 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h639 : selbergScaledTerm 100000000 639 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h640 : selbergScaledTerm 100000000 640 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 608 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 608 1 = 297619 := selbergScaledBlock_step b0 h609
    have b2 : selbergScaledBlock 100000000 608 2 = 297619 := selbergScaledBlock_step b1 h610
    have b3 : selbergScaledBlock 100000000 608 3 = 478778 := selbergScaledBlock_step b2 h611
    have b4 : selbergScaledBlock 100000000 608 4 = 478778 := selbergScaledBlock_step b3 h612
    have b5 : selbergScaledBlock 100000000 608 5 = 642176 := selbergScaledBlock_step b4 h613
    have b6 : selbergScaledBlock 100000000 608 6 = 642176 := selbergScaledBlock_step b5 h614
    have b7 : selbergScaledBlock 100000000 608 7 = 954676 := selbergScaledBlock_step b6 h615
    have b8 : selbergScaledBlock 100000000 608 8 = 954676 := selbergScaledBlock_step b7 h616
    have b9 : selbergScaledBlock 100000000 608 9 = 1117013 := selbergScaledBlock_step b8 h617
    have b10 : selbergScaledBlock 100000000 608 10 = 1117013 := selbergScaledBlock_step b9 h618
    have b11 : selbergScaledBlock 100000000 608 11 = 1278825 := selbergScaledBlock_step b10 h619
    have b12 : selbergScaledBlock 100000000 608 12 = 1278825 := selbergScaledBlock_step b11 h620
    have b13 : selbergScaledBlock 100000000 608 13 = 1278825 := selbergScaledBlock_step b12 h621
    have b14 : selbergScaledBlock 100000000 608 14 = 1278825 := selbergScaledBlock_step b13 h622
    have b15 : selbergScaledBlock 100000000 608 15 = 1468218 := selbergScaledBlock_step b14 h623
    have b16 : selbergScaledBlock 100000000 608 16 = 1468218 := selbergScaledBlock_step b15 h624
    have b17 : selbergScaledBlock 100000000 608 17 = 1468218 := selbergScaledBlock_step b16 h625
    have b18 : selbergScaledBlock 100000000 608 18 = 1468218 := selbergScaledBlock_step b17 h626
    have b19 : selbergScaledBlock 100000000 608 19 = 1745995 := selbergScaledBlock_step b18 h627
    have b20 : selbergScaledBlock 100000000 608 20 = 1745995 := selbergScaledBlock_step b19 h628
    have b21 : selbergScaledBlock 100000000 608 21 = 1919606 := selbergScaledBlock_step b20 h629
    have b22 : selbergScaledBlock 100000000 608 22 = 1919606 := selbergScaledBlock_step b21 h630
    have b23 : selbergScaledBlock 100000000 608 23 = 2078336 := selbergScaledBlock_step b22 h631
    have b24 : selbergScaledBlock 100000000 608 24 = 2078336 := selbergScaledBlock_step b23 h632
    have b25 : selbergScaledBlock 100000000 608 25 = 2316431 := selbergScaledBlock_step b24 h633
    have b26 : selbergScaledBlock 100000000 608 26 = 2316431 := selbergScaledBlock_step b25 h634
    have b27 : selbergScaledBlock 100000000 608 27 = 2514843 := selbergScaledBlock_step b26 h635
    have b28 : selbergScaledBlock 100000000 608 28 = 2514843 := selbergScaledBlock_step b27 h636
    have b29 : selbergScaledBlock 100000000 608 29 = 2514843 := selbergScaledBlock_step b28 h637
    have b30 : selbergScaledBlock 100000000 608 30 = 2514843 := selbergScaledBlock_step b29 h638
    have b31 : selbergScaledBlock 100000000 608 31 = 2514843 := selbergScaledBlock_step b30 h639
    have b32 : selbergScaledBlock 100000000 608 32 = 2514843 := selbergScaledBlock_step b31 h640
    exact b32
  ·
    have h641 : selbergScaledTerm 100000000 641 = 156250 := by
      rw [selbergScaledTerm_of_factors _ _ [641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h642 : selbergScaledTerm 100000000 642 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h643 : selbergScaledTerm 100000000 643 = 155763 := by
      rw [selbergScaledTerm_of_factors _ _ [643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h644 : selbergScaledTerm 100000000 644 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h645 : selbergScaledTerm 100000000 645 = 297619 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h646 : selbergScaledTerm 100000000 646 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h647 : selbergScaledTerm 100000000 647 = 154798 := by
      rw [selbergScaledTerm_of_factors _ _ [647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h648 : selbergScaledTerm 100000000 648 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h649 : selbergScaledTerm 100000000 649 = 172413 := by
      rw [selbergScaledTerm_of_factors _ _ [11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h650 : selbergScaledTerm 100000000 650 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h651 : selbergScaledTerm 100000000 651 = 277777 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h652 : selbergScaledTerm 100000000 652 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h653 : selbergScaledTerm 100000000 653 = 153374 := by
      rw [selbergScaledTerm_of_factors _ _ [653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h654 : selbergScaledTerm 100000000 654 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h655 : selbergScaledTerm 100000000 655 = 192307 := by
      rw [selbergScaledTerm_of_factors _ _ [5,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h656 : selbergScaledTerm 100000000 656 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h657 : selbergScaledTerm 100000000 657 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h658 : selbergScaledTerm 100000000 658 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h659 : selbergScaledTerm 100000000 659 = 151975 := by
      rw [selbergScaledTerm_of_factors _ _ [659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h660 : selbergScaledTerm 100000000 660 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h661 : selbergScaledTerm 100000000 661 = 151515 := by
      rw [selbergScaledTerm_of_factors _ _ [661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h662 : selbergScaledTerm 100000000 662 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h663 : selbergScaledTerm 100000000 663 = 260416 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h664 : selbergScaledTerm 100000000 664 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h665 : selbergScaledTerm 100000000 665 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h666 : selbergScaledTerm 100000000 666 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h667 : selbergScaledTerm 100000000 667 = 162337 := by
      rw [selbergScaledTerm_of_factors _ _ [23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h668 : selbergScaledTerm 100000000 668 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h669 : selbergScaledTerm 100000000 669 = 225225 := by
      rw [selbergScaledTerm_of_factors _ _ [3,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h670 : selbergScaledTerm 100000000 670 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h671 : selbergScaledTerm 100000000 671 = 166666 := by
      rw [selbergScaledTerm_of_factors _ _ [11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h672 : selbergScaledTerm 100000000 672 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 640 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 640 1 = 156250 := selbergScaledBlock_step b0 h641
    have b2 : selbergScaledBlock 100000000 640 2 = 156250 := selbergScaledBlock_step b1 h642
    have b3 : selbergScaledBlock 100000000 640 3 = 312013 := selbergScaledBlock_step b2 h643
    have b4 : selbergScaledBlock 100000000 640 4 = 312013 := selbergScaledBlock_step b3 h644
    have b5 : selbergScaledBlock 100000000 640 5 = 609632 := selbergScaledBlock_step b4 h645
    have b6 : selbergScaledBlock 100000000 640 6 = 609632 := selbergScaledBlock_step b5 h646
    have b7 : selbergScaledBlock 100000000 640 7 = 764430 := selbergScaledBlock_step b6 h647
    have b8 : selbergScaledBlock 100000000 640 8 = 764430 := selbergScaledBlock_step b7 h648
    have b9 : selbergScaledBlock 100000000 640 9 = 936843 := selbergScaledBlock_step b8 h649
    have b10 : selbergScaledBlock 100000000 640 10 = 936843 := selbergScaledBlock_step b9 h650
    have b11 : selbergScaledBlock 100000000 640 11 = 1214620 := selbergScaledBlock_step b10 h651
    have b12 : selbergScaledBlock 100000000 640 12 = 1214620 := selbergScaledBlock_step b11 h652
    have b13 : selbergScaledBlock 100000000 640 13 = 1367994 := selbergScaledBlock_step b12 h653
    have b14 : selbergScaledBlock 100000000 640 14 = 1367994 := selbergScaledBlock_step b13 h654
    have b15 : selbergScaledBlock 100000000 640 15 = 1560301 := selbergScaledBlock_step b14 h655
    have b16 : selbergScaledBlock 100000000 640 16 = 1560301 := selbergScaledBlock_step b15 h656
    have b17 : selbergScaledBlock 100000000 640 17 = 1560301 := selbergScaledBlock_step b16 h657
    have b18 : selbergScaledBlock 100000000 640 18 = 1560301 := selbergScaledBlock_step b17 h658
    have b19 : selbergScaledBlock 100000000 640 19 = 1712276 := selbergScaledBlock_step b18 h659
    have b20 : selbergScaledBlock 100000000 640 20 = 1712276 := selbergScaledBlock_step b19 h660
    have b21 : selbergScaledBlock 100000000 640 21 = 1863791 := selbergScaledBlock_step b20 h661
    have b22 : selbergScaledBlock 100000000 640 22 = 1863791 := selbergScaledBlock_step b21 h662
    have b23 : selbergScaledBlock 100000000 640 23 = 2124207 := selbergScaledBlock_step b22 h663
    have b24 : selbergScaledBlock 100000000 640 24 = 2124207 := selbergScaledBlock_step b23 h664
    have b25 : selbergScaledBlock 100000000 640 25 = 2355688 := selbergScaledBlock_step b24 h665
    have b26 : selbergScaledBlock 100000000 640 26 = 2355688 := selbergScaledBlock_step b25 h666
    have b27 : selbergScaledBlock 100000000 640 27 = 2518025 := selbergScaledBlock_step b26 h667
    have b28 : selbergScaledBlock 100000000 640 28 = 2518025 := selbergScaledBlock_step b27 h668
    have b29 : selbergScaledBlock 100000000 640 29 = 2743250 := selbergScaledBlock_step b28 h669
    have b30 : selbergScaledBlock 100000000 640 30 = 2743250 := selbergScaledBlock_step b29 h670
    have b31 : selbergScaledBlock 100000000 640 31 = 2909916 := selbergScaledBlock_step b30 h671
    have b32 : selbergScaledBlock 100000000 640 32 = 2909916 := selbergScaledBlock_step b31 h672
    exact b32
  ·
    have h673 : selbergScaledTerm 100000000 673 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h674 : selbergScaledTerm 100000000 674 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h675 : selbergScaledTerm 100000000 675 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h676 : selbergScaledTerm 100000000 676 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h677 : selbergScaledTerm 100000000 677 = 147928 := by
      rw [selbergScaledTerm_of_factors _ _ [677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h678 : selbergScaledTerm 100000000 678 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h679 : selbergScaledTerm 100000000 679 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [7,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h680 : selbergScaledTerm 100000000 680 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h681 : selbergScaledTerm 100000000 681 = 221238 := by
      rw [selbergScaledTerm_of_factors _ _ [3,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h682 : selbergScaledTerm 100000000 682 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h683 : selbergScaledTerm 100000000 683 = 146627 := by
      rw [selbergScaledTerm_of_factors _ _ [683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h684 : selbergScaledTerm 100000000 684 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h685 : selbergScaledTerm 100000000 685 = 183823 := by
      rw [selbergScaledTerm_of_factors _ _ [5,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h686 : selbergScaledTerm 100000000 686 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h687 : selbergScaledTerm 100000000 687 = 219298 := by
      rw [selbergScaledTerm_of_factors _ _ [3,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h688 : selbergScaledTerm 100000000 688 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h689 : selbergScaledTerm 100000000 689 = 160256 := by
      rw [selbergScaledTerm_of_factors _ _ [13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h690 : selbergScaledTerm 100000000 690 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h691 : selbergScaledTerm 100000000 691 = 144927 := by
      rw [selbergScaledTerm_of_factors _ _ [691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h692 : selbergScaledTerm 100000000 692 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h693 : selbergScaledTerm 100000000 693 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h694 : selbergScaledTerm 100000000 694 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h695 : selbergScaledTerm 100000000 695 = 181159 := by
      rw [selbergScaledTerm_of_factors _ _ [5,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h696 : selbergScaledTerm 100000000 696 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h697 : selbergScaledTerm 100000000 697 = 156250 := by
      rw [selbergScaledTerm_of_factors _ _ [17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h698 : selbergScaledTerm 100000000 698 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h699 : selbergScaledTerm 100000000 699 = 215517 := by
      rw [selbergScaledTerm_of_factors _ _ [3,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h700 : selbergScaledTerm 100000000 700 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h701 : selbergScaledTerm 100000000 701 = 142857 := by
      rw [selbergScaledTerm_of_factors _ _ [701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h702 : selbergScaledTerm 100000000 702 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h703 : selbergScaledTerm 100000000 703 = 154320 := by
      rw [selbergScaledTerm_of_factors _ _ [19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h704 : selbergScaledTerm 100000000 704 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 672 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 672 1 = 148809 := selbergScaledBlock_step b0 h673
    have b2 : selbergScaledBlock 100000000 672 2 = 148809 := selbergScaledBlock_step b1 h674
    have b3 : selbergScaledBlock 100000000 672 3 = 148809 := selbergScaledBlock_step b2 h675
    have b4 : selbergScaledBlock 100000000 672 4 = 148809 := selbergScaledBlock_step b3 h676
    have b5 : selbergScaledBlock 100000000 672 5 = 296737 := selbergScaledBlock_step b4 h677
    have b6 : selbergScaledBlock 100000000 672 6 = 296737 := selbergScaledBlock_step b5 h678
    have b7 : selbergScaledBlock 100000000 672 7 = 470348 := selbergScaledBlock_step b6 h679
    have b8 : selbergScaledBlock 100000000 672 8 = 470348 := selbergScaledBlock_step b7 h680
    have b9 : selbergScaledBlock 100000000 672 9 = 691586 := selbergScaledBlock_step b8 h681
    have b10 : selbergScaledBlock 100000000 672 10 = 691586 := selbergScaledBlock_step b9 h682
    have b11 : selbergScaledBlock 100000000 672 11 = 838213 := selbergScaledBlock_step b10 h683
    have b12 : selbergScaledBlock 100000000 672 12 = 838213 := selbergScaledBlock_step b11 h684
    have b13 : selbergScaledBlock 100000000 672 13 = 1022036 := selbergScaledBlock_step b12 h685
    have b14 : selbergScaledBlock 100000000 672 14 = 1022036 := selbergScaledBlock_step b13 h686
    have b15 : selbergScaledBlock 100000000 672 15 = 1241334 := selbergScaledBlock_step b14 h687
    have b16 : selbergScaledBlock 100000000 672 16 = 1241334 := selbergScaledBlock_step b15 h688
    have b17 : selbergScaledBlock 100000000 672 17 = 1401590 := selbergScaledBlock_step b16 h689
    have b18 : selbergScaledBlock 100000000 672 18 = 1401590 := selbergScaledBlock_step b17 h690
    have b19 : selbergScaledBlock 100000000 672 19 = 1546517 := selbergScaledBlock_step b18 h691
    have b20 : selbergScaledBlock 100000000 672 20 = 1546517 := selbergScaledBlock_step b19 h692
    have b21 : selbergScaledBlock 100000000 672 21 = 1546517 := selbergScaledBlock_step b20 h693
    have b22 : selbergScaledBlock 100000000 672 22 = 1546517 := selbergScaledBlock_step b21 h694
    have b23 : selbergScaledBlock 100000000 672 23 = 1727676 := selbergScaledBlock_step b22 h695
    have b24 : selbergScaledBlock 100000000 672 24 = 1727676 := selbergScaledBlock_step b23 h696
    have b25 : selbergScaledBlock 100000000 672 25 = 1883926 := selbergScaledBlock_step b24 h697
    have b26 : selbergScaledBlock 100000000 672 26 = 1883926 := selbergScaledBlock_step b25 h698
    have b27 : selbergScaledBlock 100000000 672 27 = 2099443 := selbergScaledBlock_step b26 h699
    have b28 : selbergScaledBlock 100000000 672 28 = 2099443 := selbergScaledBlock_step b27 h700
    have b29 : selbergScaledBlock 100000000 672 29 = 2242300 := selbergScaledBlock_step b28 h701
    have b30 : selbergScaledBlock 100000000 672 30 = 2242300 := selbergScaledBlock_step b29 h702
    have b31 : selbergScaledBlock 100000000 672 31 = 2396620 := selbergScaledBlock_step b30 h703
    have b32 : selbergScaledBlock 100000000 672 32 = 2396620 := selbergScaledBlock_step b31 h704
    exact b32
  ·
    have h705 : selbergScaledTerm 100000000 705 = 271739 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h706 : selbergScaledTerm 100000000 706 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h707 : selbergScaledTerm 100000000 707 = 166666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h708 : selbergScaledTerm 100000000 708 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h709 : selbergScaledTerm 100000000 709 = 141242 := by
      rw [selbergScaledTerm_of_factors _ _ [709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h710 : selbergScaledTerm 100000000 710 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h711 : selbergScaledTerm 100000000 711 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h712 : selbergScaledTerm 100000000 712 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h713 : selbergScaledTerm 100000000 713 = 151515 := by
      rw [selbergScaledTerm_of_factors _ _ [23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h714 : selbergScaledTerm 100000000 714 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h715 : selbergScaledTerm 100000000 715 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h716 : selbergScaledTerm 100000000 716 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h717 : selbergScaledTerm 100000000 717 = 210084 := by
      rw [selbergScaledTerm_of_factors _ _ [3,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h718 : selbergScaledTerm 100000000 718 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h719 : selbergScaledTerm 100000000 719 = 139275 := by
      rw [selbergScaledTerm_of_factors _ _ [719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h720 : selbergScaledTerm 100000000 720 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h721 : selbergScaledTerm 100000000 721 = 163398 := by
      rw [selbergScaledTerm_of_factors _ _ [7,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h722 : selbergScaledTerm 100000000 722 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h723 : selbergScaledTerm 100000000 723 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h724 : selbergScaledTerm 100000000 724 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h725 : selbergScaledTerm 100000000 725 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h726 : selbergScaledTerm 100000000 726 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h727 : selbergScaledTerm 100000000 727 = 137741 := by
      rw [selbergScaledTerm_of_factors _ _ [727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h728 : selbergScaledTerm 100000000 728 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h729 : selbergScaledTerm 100000000 729 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h730 : selbergScaledTerm 100000000 730 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h731 : selbergScaledTerm 100000000 731 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h732 : selbergScaledTerm 100000000 732 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h733 : selbergScaledTerm 100000000 733 = 136612 := by
      rw [selbergScaledTerm_of_factors _ _ [733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h734 : selbergScaledTerm 100000000 734 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h735 : selbergScaledTerm 100000000 735 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h736 : selbergScaledTerm 100000000 736 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 704 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 704 1 = 271739 := selbergScaledBlock_step b0 h705
    have b2 : selbergScaledBlock 100000000 704 2 = 271739 := selbergScaledBlock_step b1 h706
    have b3 : selbergScaledBlock 100000000 704 3 = 438405 := selbergScaledBlock_step b2 h707
    have b4 : selbergScaledBlock 100000000 704 4 = 438405 := selbergScaledBlock_step b3 h708
    have b5 : selbergScaledBlock 100000000 704 5 = 579647 := selbergScaledBlock_step b4 h709
    have b6 : selbergScaledBlock 100000000 704 6 = 579647 := selbergScaledBlock_step b5 h710
    have b7 : selbergScaledBlock 100000000 704 7 = 579647 := selbergScaledBlock_step b6 h711
    have b8 : selbergScaledBlock 100000000 704 8 = 579647 := selbergScaledBlock_step b7 h712
    have b9 : selbergScaledBlock 100000000 704 9 = 731162 := selbergScaledBlock_step b8 h713
    have b10 : selbergScaledBlock 100000000 704 10 = 731162 := selbergScaledBlock_step b9 h714
    have b11 : selbergScaledBlock 100000000 704 11 = 939495 := selbergScaledBlock_step b10 h715
    have b12 : selbergScaledBlock 100000000 704 12 = 939495 := selbergScaledBlock_step b11 h716
    have b13 : selbergScaledBlock 100000000 704 13 = 1149579 := selbergScaledBlock_step b12 h717
    have b14 : selbergScaledBlock 100000000 704 14 = 1149579 := selbergScaledBlock_step b13 h718
    have b15 : selbergScaledBlock 100000000 704 15 = 1288854 := selbergScaledBlock_step b14 h719
    have b16 : selbergScaledBlock 100000000 704 16 = 1288854 := selbergScaledBlock_step b15 h720
    have b17 : selbergScaledBlock 100000000 704 17 = 1452252 := selbergScaledBlock_step b16 h721
    have b18 : selbergScaledBlock 100000000 704 18 = 1452252 := selbergScaledBlock_step b17 h722
    have b19 : selbergScaledBlock 100000000 704 19 = 1660585 := selbergScaledBlock_step b18 h723
    have b20 : selbergScaledBlock 100000000 704 20 = 1660585 := selbergScaledBlock_step b19 h724
    have b21 : selbergScaledBlock 100000000 704 21 = 1660585 := selbergScaledBlock_step b20 h725
    have b22 : selbergScaledBlock 100000000 704 22 = 1660585 := selbergScaledBlock_step b21 h726
    have b23 : selbergScaledBlock 100000000 704 23 = 1798326 := selbergScaledBlock_step b22 h727
    have b24 : selbergScaledBlock 100000000 704 24 = 1798326 := selbergScaledBlock_step b23 h728
    have b25 : selbergScaledBlock 100000000 704 25 = 1798326 := selbergScaledBlock_step b24 h729
    have b26 : selbergScaledBlock 100000000 704 26 = 1798326 := selbergScaledBlock_step b25 h730
    have b27 : selbergScaledBlock 100000000 704 27 = 1947135 := selbergScaledBlock_step b26 h731
    have b28 : selbergScaledBlock 100000000 704 28 = 1947135 := selbergScaledBlock_step b27 h732
    have b29 : selbergScaledBlock 100000000 704 29 = 2083747 := selbergScaledBlock_step b28 h733
    have b30 : selbergScaledBlock 100000000 704 30 = 2083747 := selbergScaledBlock_step b29 h734
    have b31 : selbergScaledBlock 100000000 704 31 = 2083747 := selbergScaledBlock_step b30 h735
    have b32 : selbergScaledBlock 100000000 704 32 = 2083747 := selbergScaledBlock_step b31 h736
    exact b32

end Subcubic.SelbergFinite
