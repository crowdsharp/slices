import Subcubic.Wheel210FinitePart07

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_08 :
    wheelScaledBlock 100000000 562 14 = 529429 ∧
    wheelScaledBlock 100000000 576 64 = 2390622 ∧
    wheelScaledBlock 100000000 640 6 = 312013 ∧
    wheelScaledBlock 100000000 646 58 = 2315052 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h563 : wheelScaledTerm 100000000 563 = 177935 := by
      rw [wheelScaledTerm_of_factors _ _ [563] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h564 : wheelScaledTerm 100000000 564 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h565 : wheelScaledTerm 100000000 565 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h566 : wheelScaledTerm 100000000 566 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h567 : wheelScaledTerm 100000000 567 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h568 : wheelScaledTerm 100000000 568 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h569 : wheelScaledTerm 100000000 569 = 176056 := by
      rw [wheelScaledTerm_of_factors _ _ [569] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h570 : wheelScaledTerm 100000000 570 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h571 : wheelScaledTerm 100000000 571 = 175438 := by
      rw [wheelScaledTerm_of_factors _ _ [571] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h572 : wheelScaledTerm 100000000 572 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h573 : wheelScaledTerm 100000000 573 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h574 : wheelScaledTerm 100000000 574 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h575 : wheelScaledTerm 100000000 575 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h576 : wheelScaledTerm 100000000 576 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 562 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 562 1 = 177935 := wheelScaledBlock_step b0 h563
    have b2 : wheelScaledBlock 100000000 562 2 = 177935 := wheelScaledBlock_step b1 h564
    have b3 : wheelScaledBlock 100000000 562 3 = 177935 := wheelScaledBlock_step b2 h565
    have b4 : wheelScaledBlock 100000000 562 4 = 177935 := wheelScaledBlock_step b3 h566
    have b5 : wheelScaledBlock 100000000 562 5 = 177935 := wheelScaledBlock_step b4 h567
    have b6 : wheelScaledBlock 100000000 562 6 = 177935 := wheelScaledBlock_step b5 h568
    have b7 : wheelScaledBlock 100000000 562 7 = 353991 := wheelScaledBlock_step b6 h569
    have b8 : wheelScaledBlock 100000000 562 8 = 353991 := wheelScaledBlock_step b7 h570
    have b9 : wheelScaledBlock 100000000 562 9 = 529429 := wheelScaledBlock_step b8 h571
    have b10 : wheelScaledBlock 100000000 562 10 = 529429 := wheelScaledBlock_step b9 h572
    have b11 : wheelScaledBlock 100000000 562 11 = 529429 := wheelScaledBlock_step b10 h573
    have b12 : wheelScaledBlock 100000000 562 12 = 529429 := wheelScaledBlock_step b11 h574
    have b13 : wheelScaledBlock 100000000 562 13 = 529429 := wheelScaledBlock_step b12 h575
    have b14 : wheelScaledBlock 100000000 562 14 = 529429 := wheelScaledBlock_step b13 h576
    exact b14
  ·
    have h577 : wheelScaledTerm 100000000 577 = 173611 := by
      rw [wheelScaledTerm_of_factors _ _ [577] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h578 : wheelScaledTerm 100000000 578 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h579 : wheelScaledTerm 100000000 579 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h580 : wheelScaledTerm 100000000 580 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h581 : wheelScaledTerm 100000000 581 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h582 : wheelScaledTerm 100000000 582 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h583 : wheelScaledTerm 100000000 583 = 192307 := by
      rw [wheelScaledTerm_of_factors _ _ [11,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h584 : wheelScaledTerm 100000000 584 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h585 : wheelScaledTerm 100000000 585 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h586 : wheelScaledTerm 100000000 586 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h587 : wheelScaledTerm 100000000 587 = 170648 := by
      rw [wheelScaledTerm_of_factors _ _ [587] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h588 : wheelScaledTerm 100000000 588 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h589 : wheelScaledTerm 100000000 589 = 185185 := by
      rw [wheelScaledTerm_of_factors _ _ [19,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h590 : wheelScaledTerm 100000000 590 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h591 : wheelScaledTerm 100000000 591 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h592 : wheelScaledTerm 100000000 592 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h593 : wheelScaledTerm 100000000 593 = 168918 := by
      rw [wheelScaledTerm_of_factors _ _ [593] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h594 : wheelScaledTerm 100000000 594 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h595 : wheelScaledTerm 100000000 595 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h596 : wheelScaledTerm 100000000 596 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h597 : wheelScaledTerm 100000000 597 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h598 : wheelScaledTerm 100000000 598 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h599 : wheelScaledTerm 100000000 599 = 167224 := by
      rw [wheelScaledTerm_of_factors _ _ [599] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h600 : wheelScaledTerm 100000000 600 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h601 : wheelScaledTerm 100000000 601 = 166666 := by
      rw [wheelScaledTerm_of_factors _ _ [601] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h602 : wheelScaledTerm 100000000 602 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h603 : wheelScaledTerm 100000000 603 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h604 : wheelScaledTerm 100000000 604 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h605 : wheelScaledTerm 100000000 605 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h606 : wheelScaledTerm 100000000 606 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h607 : wheelScaledTerm 100000000 607 = 165016 := by
      rw [wheelScaledTerm_of_factors _ _ [607] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h608 : wheelScaledTerm 100000000 608 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h609 : wheelScaledTerm 100000000 609 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h610 : wheelScaledTerm 100000000 610 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h611 : wheelScaledTerm 100000000 611 = 181159 := by
      rw [wheelScaledTerm_of_factors _ _ [13,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h612 : wheelScaledTerm 100000000 612 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h613 : wheelScaledTerm 100000000 613 = 163398 := by
      rw [wheelScaledTerm_of_factors _ _ [613] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h614 : wheelScaledTerm 100000000 614 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h615 : wheelScaledTerm 100000000 615 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h616 : wheelScaledTerm 100000000 616 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h617 : wheelScaledTerm 100000000 617 = 162337 := by
      rw [wheelScaledTerm_of_factors _ _ [617] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h618 : wheelScaledTerm 100000000 618 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h619 : wheelScaledTerm 100000000 619 = 161812 := by
      rw [wheelScaledTerm_of_factors _ _ [619] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h620 : wheelScaledTerm 100000000 620 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h621 : wheelScaledTerm 100000000 621 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h622 : wheelScaledTerm 100000000 622 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h623 : wheelScaledTerm 100000000 623 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h624 : wheelScaledTerm 100000000 624 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h625 : wheelScaledTerm 100000000 625 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h626 : wheelScaledTerm 100000000 626 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h627 : wheelScaledTerm 100000000 627 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h628 : wheelScaledTerm 100000000 628 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h629 : wheelScaledTerm 100000000 629 = 173611 := by
      rw [wheelScaledTerm_of_factors _ _ [17,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h630 : wheelScaledTerm 100000000 630 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h631 : wheelScaledTerm 100000000 631 = 158730 := by
      rw [wheelScaledTerm_of_factors _ _ [631] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h632 : wheelScaledTerm 100000000 632 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h633 : wheelScaledTerm 100000000 633 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h634 : wheelScaledTerm 100000000 634 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h635 : wheelScaledTerm 100000000 635 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h636 : wheelScaledTerm 100000000 636 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h637 : wheelScaledTerm 100000000 637 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h638 : wheelScaledTerm 100000000 638 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h639 : wheelScaledTerm 100000000 639 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h640 : wheelScaledTerm 100000000 640 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 576 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 576 1 = 173611 := wheelScaledBlock_step b0 h577
    have b2 : wheelScaledBlock 100000000 576 2 = 173611 := wheelScaledBlock_step b1 h578
    have b3 : wheelScaledBlock 100000000 576 3 = 173611 := wheelScaledBlock_step b2 h579
    have b4 : wheelScaledBlock 100000000 576 4 = 173611 := wheelScaledBlock_step b3 h580
    have b5 : wheelScaledBlock 100000000 576 5 = 173611 := wheelScaledBlock_step b4 h581
    have b6 : wheelScaledBlock 100000000 576 6 = 173611 := wheelScaledBlock_step b5 h582
    have b7 : wheelScaledBlock 100000000 576 7 = 365918 := wheelScaledBlock_step b6 h583
    have b8 : wheelScaledBlock 100000000 576 8 = 365918 := wheelScaledBlock_step b7 h584
    have b9 : wheelScaledBlock 100000000 576 9 = 365918 := wheelScaledBlock_step b8 h585
    have b10 : wheelScaledBlock 100000000 576 10 = 365918 := wheelScaledBlock_step b9 h586
    have b11 : wheelScaledBlock 100000000 576 11 = 536566 := wheelScaledBlock_step b10 h587
    have b12 : wheelScaledBlock 100000000 576 12 = 536566 := wheelScaledBlock_step b11 h588
    have b13 : wheelScaledBlock 100000000 576 13 = 721751 := wheelScaledBlock_step b12 h589
    have b14 : wheelScaledBlock 100000000 576 14 = 721751 := wheelScaledBlock_step b13 h590
    have b15 : wheelScaledBlock 100000000 576 15 = 721751 := wheelScaledBlock_step b14 h591
    have b16 : wheelScaledBlock 100000000 576 16 = 721751 := wheelScaledBlock_step b15 h592
    have b17 : wheelScaledBlock 100000000 576 17 = 890669 := wheelScaledBlock_step b16 h593
    have b18 : wheelScaledBlock 100000000 576 18 = 890669 := wheelScaledBlock_step b17 h594
    have b19 : wheelScaledBlock 100000000 576 19 = 890669 := wheelScaledBlock_step b18 h595
    have b20 : wheelScaledBlock 100000000 576 20 = 890669 := wheelScaledBlock_step b19 h596
    have b21 : wheelScaledBlock 100000000 576 21 = 890669 := wheelScaledBlock_step b20 h597
    have b22 : wheelScaledBlock 100000000 576 22 = 890669 := wheelScaledBlock_step b21 h598
    have b23 : wheelScaledBlock 100000000 576 23 = 1057893 := wheelScaledBlock_step b22 h599
    have b24 : wheelScaledBlock 100000000 576 24 = 1057893 := wheelScaledBlock_step b23 h600
    have b25 : wheelScaledBlock 100000000 576 25 = 1224559 := wheelScaledBlock_step b24 h601
    have b26 : wheelScaledBlock 100000000 576 26 = 1224559 := wheelScaledBlock_step b25 h602
    have b27 : wheelScaledBlock 100000000 576 27 = 1224559 := wheelScaledBlock_step b26 h603
    have b28 : wheelScaledBlock 100000000 576 28 = 1224559 := wheelScaledBlock_step b27 h604
    have b29 : wheelScaledBlock 100000000 576 29 = 1224559 := wheelScaledBlock_step b28 h605
    have b30 : wheelScaledBlock 100000000 576 30 = 1224559 := wheelScaledBlock_step b29 h606
    have b31 : wheelScaledBlock 100000000 576 31 = 1389575 := wheelScaledBlock_step b30 h607
    have b32 : wheelScaledBlock 100000000 576 32 = 1389575 := wheelScaledBlock_step b31 h608
    have b33 : wheelScaledBlock 100000000 576 33 = 1389575 := wheelScaledBlock_step b32 h609
    have b34 : wheelScaledBlock 100000000 576 34 = 1389575 := wheelScaledBlock_step b33 h610
    have b35 : wheelScaledBlock 100000000 576 35 = 1570734 := wheelScaledBlock_step b34 h611
    have b36 : wheelScaledBlock 100000000 576 36 = 1570734 := wheelScaledBlock_step b35 h612
    have b37 : wheelScaledBlock 100000000 576 37 = 1734132 := wheelScaledBlock_step b36 h613
    have b38 : wheelScaledBlock 100000000 576 38 = 1734132 := wheelScaledBlock_step b37 h614
    have b39 : wheelScaledBlock 100000000 576 39 = 1734132 := wheelScaledBlock_step b38 h615
    have b40 : wheelScaledBlock 100000000 576 40 = 1734132 := wheelScaledBlock_step b39 h616
    have b41 : wheelScaledBlock 100000000 576 41 = 1896469 := wheelScaledBlock_step b40 h617
    have b42 : wheelScaledBlock 100000000 576 42 = 1896469 := wheelScaledBlock_step b41 h618
    have b43 : wheelScaledBlock 100000000 576 43 = 2058281 := wheelScaledBlock_step b42 h619
    have b44 : wheelScaledBlock 100000000 576 44 = 2058281 := wheelScaledBlock_step b43 h620
    have b45 : wheelScaledBlock 100000000 576 45 = 2058281 := wheelScaledBlock_step b44 h621
    have b46 : wheelScaledBlock 100000000 576 46 = 2058281 := wheelScaledBlock_step b45 h622
    have b47 : wheelScaledBlock 100000000 576 47 = 2058281 := wheelScaledBlock_step b46 h623
    have b48 : wheelScaledBlock 100000000 576 48 = 2058281 := wheelScaledBlock_step b47 h624
    have b49 : wheelScaledBlock 100000000 576 49 = 2058281 := wheelScaledBlock_step b48 h625
    have b50 : wheelScaledBlock 100000000 576 50 = 2058281 := wheelScaledBlock_step b49 h626
    have b51 : wheelScaledBlock 100000000 576 51 = 2058281 := wheelScaledBlock_step b50 h627
    have b52 : wheelScaledBlock 100000000 576 52 = 2058281 := wheelScaledBlock_step b51 h628
    have b53 : wheelScaledBlock 100000000 576 53 = 2231892 := wheelScaledBlock_step b52 h629
    have b54 : wheelScaledBlock 100000000 576 54 = 2231892 := wheelScaledBlock_step b53 h630
    have b55 : wheelScaledBlock 100000000 576 55 = 2390622 := wheelScaledBlock_step b54 h631
    have b56 : wheelScaledBlock 100000000 576 56 = 2390622 := wheelScaledBlock_step b55 h632
    have b57 : wheelScaledBlock 100000000 576 57 = 2390622 := wheelScaledBlock_step b56 h633
    have b58 : wheelScaledBlock 100000000 576 58 = 2390622 := wheelScaledBlock_step b57 h634
    have b59 : wheelScaledBlock 100000000 576 59 = 2390622 := wheelScaledBlock_step b58 h635
    have b60 : wheelScaledBlock 100000000 576 60 = 2390622 := wheelScaledBlock_step b59 h636
    have b61 : wheelScaledBlock 100000000 576 61 = 2390622 := wheelScaledBlock_step b60 h637
    have b62 : wheelScaledBlock 100000000 576 62 = 2390622 := wheelScaledBlock_step b61 h638
    have b63 : wheelScaledBlock 100000000 576 63 = 2390622 := wheelScaledBlock_step b62 h639
    have b64 : wheelScaledBlock 100000000 576 64 = 2390622 := wheelScaledBlock_step b63 h640
    exact b64
  ·
    have h641 : wheelScaledTerm 100000000 641 = 156250 := by
      rw [wheelScaledTerm_of_factors _ _ [641] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h642 : wheelScaledTerm 100000000 642 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h643 : wheelScaledTerm 100000000 643 = 155763 := by
      rw [wheelScaledTerm_of_factors _ _ [643] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h644 : wheelScaledTerm 100000000 644 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h645 : wheelScaledTerm 100000000 645 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h646 : wheelScaledTerm 100000000 646 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 640 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 640 1 = 156250 := wheelScaledBlock_step b0 h641
    have b2 : wheelScaledBlock 100000000 640 2 = 156250 := wheelScaledBlock_step b1 h642
    have b3 : wheelScaledBlock 100000000 640 3 = 312013 := wheelScaledBlock_step b2 h643
    have b4 : wheelScaledBlock 100000000 640 4 = 312013 := wheelScaledBlock_step b3 h644
    have b5 : wheelScaledBlock 100000000 640 5 = 312013 := wheelScaledBlock_step b4 h645
    have b6 : wheelScaledBlock 100000000 640 6 = 312013 := wheelScaledBlock_step b5 h646
    exact b6
  ·
    have h647 : wheelScaledTerm 100000000 647 = 154798 := by
      rw [wheelScaledTerm_of_factors _ _ [647] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h648 : wheelScaledTerm 100000000 648 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h649 : wheelScaledTerm 100000000 649 = 172413 := by
      rw [wheelScaledTerm_of_factors _ _ [11,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h650 : wheelScaledTerm 100000000 650 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h651 : wheelScaledTerm 100000000 651 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h652 : wheelScaledTerm 100000000 652 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h653 : wheelScaledTerm 100000000 653 = 153374 := by
      rw [wheelScaledTerm_of_factors _ _ [653] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h654 : wheelScaledTerm 100000000 654 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h655 : wheelScaledTerm 100000000 655 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h656 : wheelScaledTerm 100000000 656 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h657 : wheelScaledTerm 100000000 657 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h658 : wheelScaledTerm 100000000 658 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h659 : wheelScaledTerm 100000000 659 = 151975 := by
      rw [wheelScaledTerm_of_factors _ _ [659] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h660 : wheelScaledTerm 100000000 660 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h661 : wheelScaledTerm 100000000 661 = 151515 := by
      rw [wheelScaledTerm_of_factors _ _ [661] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h662 : wheelScaledTerm 100000000 662 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h663 : wheelScaledTerm 100000000 663 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h664 : wheelScaledTerm 100000000 664 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h665 : wheelScaledTerm 100000000 665 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h666 : wheelScaledTerm 100000000 666 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h667 : wheelScaledTerm 100000000 667 = 162337 := by
      rw [wheelScaledTerm_of_factors _ _ [23,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h668 : wheelScaledTerm 100000000 668 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h669 : wheelScaledTerm 100000000 669 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h670 : wheelScaledTerm 100000000 670 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h671 : wheelScaledTerm 100000000 671 = 166666 := by
      rw [wheelScaledTerm_of_factors _ _ [11,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h672 : wheelScaledTerm 100000000 672 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h673 : wheelScaledTerm 100000000 673 = 148809 := by
      rw [wheelScaledTerm_of_factors _ _ [673] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h674 : wheelScaledTerm 100000000 674 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h675 : wheelScaledTerm 100000000 675 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h676 : wheelScaledTerm 100000000 676 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h677 : wheelScaledTerm 100000000 677 = 147928 := by
      rw [wheelScaledTerm_of_factors _ _ [677] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h678 : wheelScaledTerm 100000000 678 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h679 : wheelScaledTerm 100000000 679 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h680 : wheelScaledTerm 100000000 680 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h681 : wheelScaledTerm 100000000 681 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h682 : wheelScaledTerm 100000000 682 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h683 : wheelScaledTerm 100000000 683 = 146627 := by
      rw [wheelScaledTerm_of_factors _ _ [683] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h684 : wheelScaledTerm 100000000 684 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h685 : wheelScaledTerm 100000000 685 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h686 : wheelScaledTerm 100000000 686 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h687 : wheelScaledTerm 100000000 687 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h688 : wheelScaledTerm 100000000 688 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h689 : wheelScaledTerm 100000000 689 = 160256 := by
      rw [wheelScaledTerm_of_factors _ _ [13,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h690 : wheelScaledTerm 100000000 690 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h691 : wheelScaledTerm 100000000 691 = 144927 := by
      rw [wheelScaledTerm_of_factors _ _ [691] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h692 : wheelScaledTerm 100000000 692 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h693 : wheelScaledTerm 100000000 693 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h694 : wheelScaledTerm 100000000 694 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h695 : wheelScaledTerm 100000000 695 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h696 : wheelScaledTerm 100000000 696 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h697 : wheelScaledTerm 100000000 697 = 156250 := by
      rw [wheelScaledTerm_of_factors _ _ [17,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h698 : wheelScaledTerm 100000000 698 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h699 : wheelScaledTerm 100000000 699 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h700 : wheelScaledTerm 100000000 700 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h701 : wheelScaledTerm 100000000 701 = 142857 := by
      rw [wheelScaledTerm_of_factors _ _ [701] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h702 : wheelScaledTerm 100000000 702 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h703 : wheelScaledTerm 100000000 703 = 154320 := by
      rw [wheelScaledTerm_of_factors _ _ [19,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h704 : wheelScaledTerm 100000000 704 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 646 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 646 1 = 154798 := wheelScaledBlock_step b0 h647
    have b2 : wheelScaledBlock 100000000 646 2 = 154798 := wheelScaledBlock_step b1 h648
    have b3 : wheelScaledBlock 100000000 646 3 = 327211 := wheelScaledBlock_step b2 h649
    have b4 : wheelScaledBlock 100000000 646 4 = 327211 := wheelScaledBlock_step b3 h650
    have b5 : wheelScaledBlock 100000000 646 5 = 327211 := wheelScaledBlock_step b4 h651
    have b6 : wheelScaledBlock 100000000 646 6 = 327211 := wheelScaledBlock_step b5 h652
    have b7 : wheelScaledBlock 100000000 646 7 = 480585 := wheelScaledBlock_step b6 h653
    have b8 : wheelScaledBlock 100000000 646 8 = 480585 := wheelScaledBlock_step b7 h654
    have b9 : wheelScaledBlock 100000000 646 9 = 480585 := wheelScaledBlock_step b8 h655
    have b10 : wheelScaledBlock 100000000 646 10 = 480585 := wheelScaledBlock_step b9 h656
    have b11 : wheelScaledBlock 100000000 646 11 = 480585 := wheelScaledBlock_step b10 h657
    have b12 : wheelScaledBlock 100000000 646 12 = 480585 := wheelScaledBlock_step b11 h658
    have b13 : wheelScaledBlock 100000000 646 13 = 632560 := wheelScaledBlock_step b12 h659
    have b14 : wheelScaledBlock 100000000 646 14 = 632560 := wheelScaledBlock_step b13 h660
    have b15 : wheelScaledBlock 100000000 646 15 = 784075 := wheelScaledBlock_step b14 h661
    have b16 : wheelScaledBlock 100000000 646 16 = 784075 := wheelScaledBlock_step b15 h662
    have b17 : wheelScaledBlock 100000000 646 17 = 784075 := wheelScaledBlock_step b16 h663
    have b18 : wheelScaledBlock 100000000 646 18 = 784075 := wheelScaledBlock_step b17 h664
    have b19 : wheelScaledBlock 100000000 646 19 = 784075 := wheelScaledBlock_step b18 h665
    have b20 : wheelScaledBlock 100000000 646 20 = 784075 := wheelScaledBlock_step b19 h666
    have b21 : wheelScaledBlock 100000000 646 21 = 946412 := wheelScaledBlock_step b20 h667
    have b22 : wheelScaledBlock 100000000 646 22 = 946412 := wheelScaledBlock_step b21 h668
    have b23 : wheelScaledBlock 100000000 646 23 = 946412 := wheelScaledBlock_step b22 h669
    have b24 : wheelScaledBlock 100000000 646 24 = 946412 := wheelScaledBlock_step b23 h670
    have b25 : wheelScaledBlock 100000000 646 25 = 1113078 := wheelScaledBlock_step b24 h671
    have b26 : wheelScaledBlock 100000000 646 26 = 1113078 := wheelScaledBlock_step b25 h672
    have b27 : wheelScaledBlock 100000000 646 27 = 1261887 := wheelScaledBlock_step b26 h673
    have b28 : wheelScaledBlock 100000000 646 28 = 1261887 := wheelScaledBlock_step b27 h674
    have b29 : wheelScaledBlock 100000000 646 29 = 1261887 := wheelScaledBlock_step b28 h675
    have b30 : wheelScaledBlock 100000000 646 30 = 1261887 := wheelScaledBlock_step b29 h676
    have b31 : wheelScaledBlock 100000000 646 31 = 1409815 := wheelScaledBlock_step b30 h677
    have b32 : wheelScaledBlock 100000000 646 32 = 1409815 := wheelScaledBlock_step b31 h678
    have b33 : wheelScaledBlock 100000000 646 33 = 1409815 := wheelScaledBlock_step b32 h679
    have b34 : wheelScaledBlock 100000000 646 34 = 1409815 := wheelScaledBlock_step b33 h680
    have b35 : wheelScaledBlock 100000000 646 35 = 1409815 := wheelScaledBlock_step b34 h681
    have b36 : wheelScaledBlock 100000000 646 36 = 1409815 := wheelScaledBlock_step b35 h682
    have b37 : wheelScaledBlock 100000000 646 37 = 1556442 := wheelScaledBlock_step b36 h683
    have b38 : wheelScaledBlock 100000000 646 38 = 1556442 := wheelScaledBlock_step b37 h684
    have b39 : wheelScaledBlock 100000000 646 39 = 1556442 := wheelScaledBlock_step b38 h685
    have b40 : wheelScaledBlock 100000000 646 40 = 1556442 := wheelScaledBlock_step b39 h686
    have b41 : wheelScaledBlock 100000000 646 41 = 1556442 := wheelScaledBlock_step b40 h687
    have b42 : wheelScaledBlock 100000000 646 42 = 1556442 := wheelScaledBlock_step b41 h688
    have b43 : wheelScaledBlock 100000000 646 43 = 1716698 := wheelScaledBlock_step b42 h689
    have b44 : wheelScaledBlock 100000000 646 44 = 1716698 := wheelScaledBlock_step b43 h690
    have b45 : wheelScaledBlock 100000000 646 45 = 1861625 := wheelScaledBlock_step b44 h691
    have b46 : wheelScaledBlock 100000000 646 46 = 1861625 := wheelScaledBlock_step b45 h692
    have b47 : wheelScaledBlock 100000000 646 47 = 1861625 := wheelScaledBlock_step b46 h693
    have b48 : wheelScaledBlock 100000000 646 48 = 1861625 := wheelScaledBlock_step b47 h694
    have b49 : wheelScaledBlock 100000000 646 49 = 1861625 := wheelScaledBlock_step b48 h695
    have b50 : wheelScaledBlock 100000000 646 50 = 1861625 := wheelScaledBlock_step b49 h696
    have b51 : wheelScaledBlock 100000000 646 51 = 2017875 := wheelScaledBlock_step b50 h697
    have b52 : wheelScaledBlock 100000000 646 52 = 2017875 := wheelScaledBlock_step b51 h698
    have b53 : wheelScaledBlock 100000000 646 53 = 2017875 := wheelScaledBlock_step b52 h699
    have b54 : wheelScaledBlock 100000000 646 54 = 2017875 := wheelScaledBlock_step b53 h700
    have b55 : wheelScaledBlock 100000000 646 55 = 2160732 := wheelScaledBlock_step b54 h701
    have b56 : wheelScaledBlock 100000000 646 56 = 2160732 := wheelScaledBlock_step b55 h702
    have b57 : wheelScaledBlock 100000000 646 57 = 2315052 := wheelScaledBlock_step b56 h703
    have b58 : wheelScaledBlock 100000000 646 58 = 2315052 := wheelScaledBlock_step b57 h704
    exact b58

end Subcubic.Wheel210.Finite
