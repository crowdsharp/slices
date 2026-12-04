import Subcubic.UpsilonPrefixPart16

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_18 :
    upsilonUpperBlock 100000000 3552 32 = 1691673818 ∧
    upsilonUpperBlock 100000000 3584 32 = 2260528901 ∧
    upsilonUpperBlock 100000000 3616 32 = 1886025470 ∧
    upsilonUpperBlock 100000000 3648 16 = 1062473320 ∧
    upsilonUpperBlock 100000000 3664 16 = 880663149 ∧
    upsilonUpperBlock 100000000 3680 32 = 2115498634 ∧
    upsilonUpperBlock 100000000 3712 10 = 357481518 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h3553 : upsilonUpperTerm 100000000 3553 = 150000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3554 : upsilonUpperTerm 100000000 3554 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3555 : upsilonUpperTerm 100000000 3555 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3556 : upsilonUpperTerm 100000000 3556 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3557 : upsilonUpperTerm 100000000 3557 = 100056243 := by
      rw [upsilonUpperTerm_of_factors _ _ [3557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3558 : upsilonUpperTerm 100000000 3558 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3559 : upsilonUpperTerm 100000000 3559 = 100056212 := by
      rw [upsilonUpperTerm_of_factors _ _ [3559] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3560 : upsilonUpperTerm 100000000 3560 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3561 : upsilonUpperTerm 100000000 3561 = 200337269 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3562 : upsilonUpperTerm 100000000 3562 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3563 : upsilonUpperTerm 100000000 3563 = 133858268 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3564 : upsilonUpperTerm 100000000 3564 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3565 : upsilonUpperTerm 100000000 3565 = 174545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3566 : upsilonUpperTerm 100000000 3566 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3567 : upsilonUpperTerm 100000000 3567 = 225000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,29,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3568 : upsilonUpperTerm 100000000 3568 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3569 : upsilonUpperTerm 100000000 3569 = 107317074 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3570 : upsilonUpperTerm 100000000 3570 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3571 : upsilonUpperTerm 100000000 3571 = 100056023 := by
      rw [upsilonUpperTerm_of_factors _ _ [3571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3572 : upsilonUpperTerm 100000000 3572 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3573 : upsilonUpperTerm 100000000 3573 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3574 : upsilonUpperTerm 100000000 3574 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3575 : upsilonUpperTerm 100000000 3575 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3576 : upsilonUpperTerm 100000000 3576 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3577 : upsilonUpperTerm 100000000 3577 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3578 : upsilonUpperTerm 100000000 3578 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3579 : upsilonUpperTerm 100000000 3579 = 200335571 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3580 : upsilonUpperTerm 100000000 3580 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3581 : upsilonUpperTerm 100000000 3581 = 100055866 := by
      rw [upsilonUpperTerm_of_factors _ _ [3581] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3582 : upsilonUpperTerm 100000000 3582 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3583 : upsilonUpperTerm 100000000 3583 = 100055835 := by
      rw [upsilonUpperTerm_of_factors _ _ [3583] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3584 : upsilonUpperTerm 100000000 3584 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3552 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3552 1 = 150000001 := upsilonUpperBlock_step b0 h3553
    have b2 : upsilonUpperBlock 100000000 3552 2 = 150000001 := upsilonUpperBlock_step b1 h3554
    have b3 : upsilonUpperBlock 100000000 3552 3 = 150000001 := upsilonUpperBlock_step b2 h3555
    have b4 : upsilonUpperBlock 100000000 3552 4 = 150000001 := upsilonUpperBlock_step b3 h3556
    have b5 : upsilonUpperBlock 100000000 3552 5 = 250056244 := upsilonUpperBlock_step b4 h3557
    have b6 : upsilonUpperBlock 100000000 3552 6 = 250056244 := upsilonUpperBlock_step b5 h3558
    have b7 : upsilonUpperBlock 100000000 3552 7 = 350112456 := upsilonUpperBlock_step b6 h3559
    have b8 : upsilonUpperBlock 100000000 3552 8 = 350112456 := upsilonUpperBlock_step b7 h3560
    have b9 : upsilonUpperBlock 100000000 3552 9 = 550449725 := upsilonUpperBlock_step b8 h3561
    have b10 : upsilonUpperBlock 100000000 3552 10 = 550449725 := upsilonUpperBlock_step b9 h3562
    have b11 : upsilonUpperBlock 100000000 3552 11 = 684307993 := upsilonUpperBlock_step b10 h3563
    have b12 : upsilonUpperBlock 100000000 3552 12 = 684307993 := upsilonUpperBlock_step b11 h3564
    have b13 : upsilonUpperBlock 100000000 3552 13 = 858853448 := upsilonUpperBlock_step b12 h3565
    have b14 : upsilonUpperBlock 100000000 3552 14 = 858853448 := upsilonUpperBlock_step b13 h3566
    have b15 : upsilonUpperBlock 100000000 3552 15 = 1083853449 := upsilonUpperBlock_step b14 h3567
    have b16 : upsilonUpperBlock 100000000 3552 16 = 1083853449 := upsilonUpperBlock_step b15 h3568
    have b17 : upsilonUpperBlock 100000000 3552 17 = 1191170523 := upsilonUpperBlock_step b16 h3569
    have b18 : upsilonUpperBlock 100000000 3552 18 = 1191170523 := upsilonUpperBlock_step b17 h3570
    have b19 : upsilonUpperBlock 100000000 3552 19 = 1291226546 := upsilonUpperBlock_step b18 h3571
    have b20 : upsilonUpperBlock 100000000 3552 20 = 1291226546 := upsilonUpperBlock_step b19 h3572
    have b21 : upsilonUpperBlock 100000000 3552 21 = 1291226546 := upsilonUpperBlock_step b20 h3573
    have b22 : upsilonUpperBlock 100000000 3552 22 = 1291226546 := upsilonUpperBlock_step b21 h3574
    have b23 : upsilonUpperBlock 100000000 3552 23 = 1291226546 := upsilonUpperBlock_step b22 h3575
    have b24 : upsilonUpperBlock 100000000 3552 24 = 1291226546 := upsilonUpperBlock_step b23 h3576
    have b25 : upsilonUpperBlock 100000000 3552 25 = 1291226546 := upsilonUpperBlock_step b24 h3577
    have b26 : upsilonUpperBlock 100000000 3552 26 = 1291226546 := upsilonUpperBlock_step b25 h3578
    have b27 : upsilonUpperBlock 100000000 3552 27 = 1491562117 := upsilonUpperBlock_step b26 h3579
    have b28 : upsilonUpperBlock 100000000 3552 28 = 1491562117 := upsilonUpperBlock_step b27 h3580
    have b29 : upsilonUpperBlock 100000000 3552 29 = 1591617983 := upsilonUpperBlock_step b28 h3581
    have b30 : upsilonUpperBlock 100000000 3552 30 = 1591617983 := upsilonUpperBlock_step b29 h3582
    have b31 : upsilonUpperBlock 100000000 3552 31 = 1691673818 := upsilonUpperBlock_step b30 h3583
    have b32 : upsilonUpperBlock 100000000 3552 32 = 1691673818 := upsilonUpperBlock_step b31 h3584
    exact b32
  ·
    have h3585 : upsilonUpperTerm 100000000 3585 = 302521009 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3586 : upsilonUpperTerm 100000000 3586 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3587 : upsilonUpperTerm 100000000 3587 = 113571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3588 : upsilonUpperTerm 100000000 3588 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3589 : upsilonUpperTerm 100000000 3589 = 107754630 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3590 : upsilonUpperTerm 100000000 3590 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3591 : upsilonUpperTerm 100000000 3591 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3592 : upsilonUpperTerm 100000000 3592 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3593 : upsilonUpperTerm 100000000 3593 = 100055680 := by
      rw [upsilonUpperTerm_of_factors _ _ [3593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3594 : upsilonUpperTerm 100000000 3594 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3595 : upsilonUpperTerm 100000000 3595 = 150417828 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3596 : upsilonUpperTerm 100000000 3596 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3597 : upsilonUpperTerm 100000000 3597 = 244444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3598 : upsilonUpperTerm 100000000 3598 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3599 : upsilonUpperTerm 100000000 3599 = 106896552 := by
      rw [upsilonUpperTerm_of_factors _ _ [59,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3600 : upsilonUpperTerm 100000000 3600 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3601 : upsilonUpperTerm 100000000 3601 = 117512078 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3602 : upsilonUpperTerm 100000000 3602 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3603 : upsilonUpperTerm 100000000 3603 = 200333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1201] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3604 : upsilonUpperTerm 100000000 3604 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3605 : upsilonUpperTerm 100000000 3605 = 203921569 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3606 : upsilonUpperTerm 100000000 3606 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3607 : upsilonUpperTerm 100000000 3607 = 100055464 := by
      rw [upsilonUpperTerm_of_factors _ _ [3607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3608 : upsilonUpperTerm 100000000 3608 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3609 : upsilonUpperTerm 100000000 3609 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3610 : upsilonUpperTerm 100000000 3610 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3611 : upsilonUpperTerm 100000000 3611 = 110489511 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3612 : upsilonUpperTerm 100000000 3612 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3613 : upsilonUpperTerm 100000000 3613 = 100055371 := by
      rw [upsilonUpperTerm_of_factors _ _ [3613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3614 : upsilonUpperTerm 100000000 3614 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3615 : upsilonUpperTerm 100000000 3615 = 302500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3616 : upsilonUpperTerm 100000000 3616 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3584 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3584 1 = 302521009 := upsilonUpperBlock_step b0 h3585
    have b2 : upsilonUpperBlock 100000000 3584 2 = 302521009 := upsilonUpperBlock_step b1 h3586
    have b3 : upsilonUpperBlock 100000000 3584 3 = 416092438 := upsilonUpperBlock_step b2 h3587
    have b4 : upsilonUpperBlock 100000000 3584 4 = 416092438 := upsilonUpperBlock_step b3 h3588
    have b5 : upsilonUpperBlock 100000000 3584 5 = 523847068 := upsilonUpperBlock_step b4 h3589
    have b6 : upsilonUpperBlock 100000000 3584 6 = 523847068 := upsilonUpperBlock_step b5 h3590
    have b7 : upsilonUpperBlock 100000000 3584 7 = 523847068 := upsilonUpperBlock_step b6 h3591
    have b8 : upsilonUpperBlock 100000000 3584 8 = 523847068 := upsilonUpperBlock_step b7 h3592
    have b9 : upsilonUpperBlock 100000000 3584 9 = 623902748 := upsilonUpperBlock_step b8 h3593
    have b10 : upsilonUpperBlock 100000000 3584 10 = 623902748 := upsilonUpperBlock_step b9 h3594
    have b11 : upsilonUpperBlock 100000000 3584 11 = 774320576 := upsilonUpperBlock_step b10 h3595
    have b12 : upsilonUpperBlock 100000000 3584 12 = 774320576 := upsilonUpperBlock_step b11 h3596
    have b13 : upsilonUpperBlock 100000000 3584 13 = 1018765021 := upsilonUpperBlock_step b12 h3597
    have b14 : upsilonUpperBlock 100000000 3584 14 = 1018765021 := upsilonUpperBlock_step b13 h3598
    have b15 : upsilonUpperBlock 100000000 3584 15 = 1125661573 := upsilonUpperBlock_step b14 h3599
    have b16 : upsilonUpperBlock 100000000 3584 16 = 1125661573 := upsilonUpperBlock_step b15 h3600
    have b17 : upsilonUpperBlock 100000000 3584 17 = 1243173651 := upsilonUpperBlock_step b16 h3601
    have b18 : upsilonUpperBlock 100000000 3584 18 = 1243173651 := upsilonUpperBlock_step b17 h3602
    have b19 : upsilonUpperBlock 100000000 3584 19 = 1443506985 := upsilonUpperBlock_step b18 h3603
    have b20 : upsilonUpperBlock 100000000 3584 20 = 1443506985 := upsilonUpperBlock_step b19 h3604
    have b21 : upsilonUpperBlock 100000000 3584 21 = 1647428554 := upsilonUpperBlock_step b20 h3605
    have b22 : upsilonUpperBlock 100000000 3584 22 = 1647428554 := upsilonUpperBlock_step b21 h3606
    have b23 : upsilonUpperBlock 100000000 3584 23 = 1747484018 := upsilonUpperBlock_step b22 h3607
    have b24 : upsilonUpperBlock 100000000 3584 24 = 1747484018 := upsilonUpperBlock_step b23 h3608
    have b25 : upsilonUpperBlock 100000000 3584 25 = 1747484018 := upsilonUpperBlock_step b24 h3609
    have b26 : upsilonUpperBlock 100000000 3584 26 = 1747484018 := upsilonUpperBlock_step b25 h3610
    have b27 : upsilonUpperBlock 100000000 3584 27 = 1857973529 := upsilonUpperBlock_step b26 h3611
    have b28 : upsilonUpperBlock 100000000 3584 28 = 1857973529 := upsilonUpperBlock_step b27 h3612
    have b29 : upsilonUpperBlock 100000000 3584 29 = 1958028900 := upsilonUpperBlock_step b28 h3613
    have b30 : upsilonUpperBlock 100000000 3584 30 = 1958028900 := upsilonUpperBlock_step b29 h3614
    have b31 : upsilonUpperBlock 100000000 3584 31 = 2260528901 := upsilonUpperBlock_step b30 h3615
    have b32 : upsilonUpperBlock 100000000 3584 32 = 2260528901 := upsilonUpperBlock_step b31 h3616
    exact b32
  ·
    have h3617 : upsilonUpperTerm 100000000 3617 = 100055310 := by
      rw [upsilonUpperTerm_of_factors _ _ [3617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3618 : upsilonUpperTerm 100000000 3618 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3619 : upsilonUpperTerm 100000000 3619 = 166956522 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3620 : upsilonUpperTerm 100000000 3620 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3621 : upsilonUpperTerm 100000000 3621 = 231428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3622 : upsilonUpperTerm 100000000 3622 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3623 : upsilonUpperTerm 100000000 3623 = 100055219 := by
      rw [upsilonUpperTerm_of_factors _ _ [3623] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3624 : upsilonUpperTerm 100000000 3624 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3625 : upsilonUpperTerm 100000000 3625 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3626 : upsilonUpperTerm 100000000 3626 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3627 : upsilonUpperTerm 100000000 3627 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3628 : upsilonUpperTerm 100000000 3628 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3629 : upsilonUpperTerm 100000000 3629 = 112280702 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3630 : upsilonUpperTerm 100000000 3630 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3631 : upsilonUpperTerm 100000000 3631 = 100055097 := by
      rw [upsilonUpperTerm_of_factors _ _ [3631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3632 : upsilonUpperTerm 100000000 3632 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3633 : upsilonUpperTerm 100000000 3633 = 269767442 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3634 : upsilonUpperTerm 100000000 3634 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3635 : upsilonUpperTerm 100000000 3635 = 150413224 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3636 : upsilonUpperTerm 100000000 3636 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3637 : upsilonUpperTerm 100000000 3637 = 100055006 := by
      rw [upsilonUpperTerm_of_factors _ _ [3637] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3638 : upsilonUpperTerm 100000000 3638 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3639 : upsilonUpperTerm 100000000 3639 = 200330034 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3640 : upsilonUpperTerm 100000000 3640 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3641 : upsilonUpperTerm 100000000 3641 = 120727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3642 : upsilonUpperTerm 100000000 3642 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3643 : upsilonUpperTerm 100000000 3643 = 100054915 := by
      rw [upsilonUpperTerm_of_factors _ _ [3643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3644 : upsilonUpperTerm 100000000 3644 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3645 : upsilonUpperTerm 100000000 3645 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3646 : upsilonUpperTerm 100000000 3646 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3647 : upsilonUpperTerm 100000000 3647 = 133846154 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3648 : upsilonUpperTerm 100000000 3648 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3616 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3616 1 = 100055310 := upsilonUpperBlock_step b0 h3617
    have b2 : upsilonUpperBlock 100000000 3616 2 = 100055310 := upsilonUpperBlock_step b1 h3618
    have b3 : upsilonUpperBlock 100000000 3616 3 = 267011832 := upsilonUpperBlock_step b2 h3619
    have b4 : upsilonUpperBlock 100000000 3616 4 = 267011832 := upsilonUpperBlock_step b3 h3620
    have b5 : upsilonUpperBlock 100000000 3616 5 = 498440404 := upsilonUpperBlock_step b4 h3621
    have b6 : upsilonUpperBlock 100000000 3616 6 = 498440404 := upsilonUpperBlock_step b5 h3622
    have b7 : upsilonUpperBlock 100000000 3616 7 = 598495623 := upsilonUpperBlock_step b6 h3623
    have b8 : upsilonUpperBlock 100000000 3616 8 = 598495623 := upsilonUpperBlock_step b7 h3624
    have b9 : upsilonUpperBlock 100000000 3616 9 = 598495623 := upsilonUpperBlock_step b8 h3625
    have b10 : upsilonUpperBlock 100000000 3616 10 = 598495623 := upsilonUpperBlock_step b9 h3626
    have b11 : upsilonUpperBlock 100000000 3616 11 = 598495623 := upsilonUpperBlock_step b10 h3627
    have b12 : upsilonUpperBlock 100000000 3616 12 = 598495623 := upsilonUpperBlock_step b11 h3628
    have b13 : upsilonUpperBlock 100000000 3616 13 = 710776325 := upsilonUpperBlock_step b12 h3629
    have b14 : upsilonUpperBlock 100000000 3616 14 = 710776325 := upsilonUpperBlock_step b13 h3630
    have b15 : upsilonUpperBlock 100000000 3616 15 = 810831422 := upsilonUpperBlock_step b14 h3631
    have b16 : upsilonUpperBlock 100000000 3616 16 = 810831422 := upsilonUpperBlock_step b15 h3632
    have b17 : upsilonUpperBlock 100000000 3616 17 = 1080598864 := upsilonUpperBlock_step b16 h3633
    have b18 : upsilonUpperBlock 100000000 3616 18 = 1080598864 := upsilonUpperBlock_step b17 h3634
    have b19 : upsilonUpperBlock 100000000 3616 19 = 1231012088 := upsilonUpperBlock_step b18 h3635
    have b20 : upsilonUpperBlock 100000000 3616 20 = 1231012088 := upsilonUpperBlock_step b19 h3636
    have b21 : upsilonUpperBlock 100000000 3616 21 = 1331067094 := upsilonUpperBlock_step b20 h3637
    have b22 : upsilonUpperBlock 100000000 3616 22 = 1331067094 := upsilonUpperBlock_step b21 h3638
    have b23 : upsilonUpperBlock 100000000 3616 23 = 1531397128 := upsilonUpperBlock_step b22 h3639
    have b24 : upsilonUpperBlock 100000000 3616 24 = 1531397128 := upsilonUpperBlock_step b23 h3640
    have b25 : upsilonUpperBlock 100000000 3616 25 = 1652124401 := upsilonUpperBlock_step b24 h3641
    have b26 : upsilonUpperBlock 100000000 3616 26 = 1652124401 := upsilonUpperBlock_step b25 h3642
    have b27 : upsilonUpperBlock 100000000 3616 27 = 1752179316 := upsilonUpperBlock_step b26 h3643
    have b28 : upsilonUpperBlock 100000000 3616 28 = 1752179316 := upsilonUpperBlock_step b27 h3644
    have b29 : upsilonUpperBlock 100000000 3616 29 = 1752179316 := upsilonUpperBlock_step b28 h3645
    have b30 : upsilonUpperBlock 100000000 3616 30 = 1752179316 := upsilonUpperBlock_step b29 h3646
    have b31 : upsilonUpperBlock 100000000 3616 31 = 1886025470 := upsilonUpperBlock_step b30 h3647
    have b32 : upsilonUpperBlock 100000000 3616 32 = 1886025470 := upsilonUpperBlock_step b31 h3648
    exact b32
  ·
    have h3649 : upsilonUpperTerm 100000000 3649 = 107386364 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3650 : upsilonUpperTerm 100000000 3650 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3651 : upsilonUpperTerm 100000000 3651 = 200328948 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3652 : upsilonUpperTerm 100000000 3652 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3653 : upsilonUpperTerm 100000000 3653 = 117500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3654 : upsilonUpperTerm 100000000 3654 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3655 : upsilonUpperTerm 100000000 3655 = 176785715 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3656 : upsilonUpperTerm 100000000 3656 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3657 : upsilonUpperTerm 100000000 3657 = 226573427 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3658 : upsilonUpperTerm 100000000 3658 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3659 : upsilonUpperTerm 100000000 3659 = 100054675 := by
      rw [upsilonUpperTerm_of_factors _ _ [3659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3660 : upsilonUpperTerm 100000000 3660 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3661 : upsilonUpperTerm 100000000 3661 = 133844190 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3662 : upsilonUpperTerm 100000000 3662 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3663 : upsilonUpperTerm 100000000 3663 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3664 : upsilonUpperTerm 100000000 3664 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3648 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3648 1 = 107386364 := upsilonUpperBlock_step b0 h3649
    have b2 : upsilonUpperBlock 100000000 3648 2 = 107386364 := upsilonUpperBlock_step b1 h3650
    have b3 : upsilonUpperBlock 100000000 3648 3 = 307715312 := upsilonUpperBlock_step b2 h3651
    have b4 : upsilonUpperBlock 100000000 3648 4 = 307715312 := upsilonUpperBlock_step b3 h3652
    have b5 : upsilonUpperBlock 100000000 3648 5 = 425215313 := upsilonUpperBlock_step b4 h3653
    have b6 : upsilonUpperBlock 100000000 3648 6 = 425215313 := upsilonUpperBlock_step b5 h3654
    have b7 : upsilonUpperBlock 100000000 3648 7 = 602001028 := upsilonUpperBlock_step b6 h3655
    have b8 : upsilonUpperBlock 100000000 3648 8 = 602001028 := upsilonUpperBlock_step b7 h3656
    have b9 : upsilonUpperBlock 100000000 3648 9 = 828574455 := upsilonUpperBlock_step b8 h3657
    have b10 : upsilonUpperBlock 100000000 3648 10 = 828574455 := upsilonUpperBlock_step b9 h3658
    have b11 : upsilonUpperBlock 100000000 3648 11 = 928629130 := upsilonUpperBlock_step b10 h3659
    have b12 : upsilonUpperBlock 100000000 3648 12 = 928629130 := upsilonUpperBlock_step b11 h3660
    have b13 : upsilonUpperBlock 100000000 3648 13 = 1062473320 := upsilonUpperBlock_step b12 h3661
    have b14 : upsilonUpperBlock 100000000 3648 14 = 1062473320 := upsilonUpperBlock_step b13 h3662
    have b15 : upsilonUpperBlock 100000000 3648 15 = 1062473320 := upsilonUpperBlock_step b14 h3663
    have b16 : upsilonUpperBlock 100000000 3648 16 = 1062473320 := upsilonUpperBlock_step b15 h3664
    exact b16
  ·
    have h3665 : upsilonUpperTerm 100000000 3665 = 150409837 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3666 : upsilonUpperTerm 100000000 3666 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3667 : upsilonUpperTerm 100000000 3667 = 112268519 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3668 : upsilonUpperTerm 100000000 3668 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3669 : upsilonUpperTerm 100000000 3669 = 200327333 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3670 : upsilonUpperTerm 100000000 3670 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3671 : upsilonUpperTerm 100000000 3671 = 100054496 := by
      rw [upsilonUpperTerm_of_factors _ _ [3671] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3672 : upsilonUpperTerm 100000000 3672 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3673 : upsilonUpperTerm 100000000 3673 = 100054467 := by
      rw [upsilonUpperTerm_of_factors _ _ [3673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3674 : upsilonUpperTerm 100000000 3674 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3675 : upsilonUpperTerm 100000000 3675 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3676 : upsilonUpperTerm 100000000 3676 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3677 : upsilonUpperTerm 100000000 3677 = 100054407 := by
      rw [upsilonUpperTerm_of_factors _ _ [3677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3678 : upsilonUpperTerm 100000000 3678 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3679 : upsilonUpperTerm 100000000 3679 = 117494090 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3680 : upsilonUpperTerm 100000000 3680 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3664 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3664 1 = 150409837 := upsilonUpperBlock_step b0 h3665
    have b2 : upsilonUpperBlock 100000000 3664 2 = 150409837 := upsilonUpperBlock_step b1 h3666
    have b3 : upsilonUpperBlock 100000000 3664 3 = 262678356 := upsilonUpperBlock_step b2 h3667
    have b4 : upsilonUpperBlock 100000000 3664 4 = 262678356 := upsilonUpperBlock_step b3 h3668
    have b5 : upsilonUpperBlock 100000000 3664 5 = 463005689 := upsilonUpperBlock_step b4 h3669
    have b6 : upsilonUpperBlock 100000000 3664 6 = 463005689 := upsilonUpperBlock_step b5 h3670
    have b7 : upsilonUpperBlock 100000000 3664 7 = 563060185 := upsilonUpperBlock_step b6 h3671
    have b8 : upsilonUpperBlock 100000000 3664 8 = 563060185 := upsilonUpperBlock_step b7 h3672
    have b9 : upsilonUpperBlock 100000000 3664 9 = 663114652 := upsilonUpperBlock_step b8 h3673
    have b10 : upsilonUpperBlock 100000000 3664 10 = 663114652 := upsilonUpperBlock_step b9 h3674
    have b11 : upsilonUpperBlock 100000000 3664 11 = 663114652 := upsilonUpperBlock_step b10 h3675
    have b12 : upsilonUpperBlock 100000000 3664 12 = 663114652 := upsilonUpperBlock_step b11 h3676
    have b13 : upsilonUpperBlock 100000000 3664 13 = 763169059 := upsilonUpperBlock_step b12 h3677
    have b14 : upsilonUpperBlock 100000000 3664 14 = 763169059 := upsilonUpperBlock_step b13 h3678
    have b15 : upsilonUpperBlock 100000000 3664 15 = 880663149 := upsilonUpperBlock_step b14 h3679
    have b16 : upsilonUpperBlock 100000000 3664 16 = 880663149 := upsilonUpperBlock_step b15 h3680
    exact b16
  ·
    have h3681 : upsilonUpperTerm 100000000 3681 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3682 : upsilonUpperTerm 100000000 3682 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3683 : upsilonUpperTerm 100000000 3683 = 108843538 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3684 : upsilonUpperTerm 100000000 3684 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3685 : upsilonUpperTerm 100000000 3685 = 185454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3686 : upsilonUpperTerm 100000000 3686 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3687 : upsilonUpperTerm 100000000 3687 = 200325733 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3688 : upsilonUpperTerm 100000000 3688 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3689 : upsilonUpperTerm 100000000 3689 = 160000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3690 : upsilonUpperTerm 100000000 3690 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3691 : upsilonUpperTerm 100000000 3691 = 100054201 := by
      rw [upsilonUpperTerm_of_factors _ _ [3691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3692 : upsilonUpperTerm 100000000 3692 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3693 : upsilonUpperTerm 100000000 3693 = 200325204 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1231] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3694 : upsilonUpperTerm 100000000 3694 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3695 : upsilonUpperTerm 100000000 3695 = 150406505 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3696 : upsilonUpperTerm 100000000 3696 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3697 : upsilonUpperTerm 100000000 3697 = 100054113 := by
      rw [upsilonUpperTerm_of_factors _ _ [3697] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3698 : upsilonUpperTerm 100000000 3698 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3699 : upsilonUpperTerm 100000000 3699 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3700 : upsilonUpperTerm 100000000 3700 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3701 : upsilonUpperTerm 100000000 3701 = 100054055 := by
      rw [upsilonUpperTerm_of_factors _ _ [3701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3702 : upsilonUpperTerm 100000000 3702 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3703 : upsilonUpperTerm 100000000 3703 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3704 : upsilonUpperTerm 100000000 3704 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3705 : upsilonUpperTerm 100000000 3705 = 388888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3706 : upsilonUpperTerm 100000000 3706 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3707 : upsilonUpperTerm 100000000 3707 = 120714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3708 : upsilonUpperTerm 100000000 3708 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3709 : upsilonUpperTerm 100000000 3709 = 100053938 := by
      rw [upsilonUpperTerm_of_factors _ _ [3709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3710 : upsilonUpperTerm 100000000 3710 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3711 : upsilonUpperTerm 100000000 3711 = 200323625 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3712 : upsilonUpperTerm 100000000 3712 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3680 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3680 1 = 0 := upsilonUpperBlock_step b0 h3681
    have b2 : upsilonUpperBlock 100000000 3680 2 = 0 := upsilonUpperBlock_step b1 h3682
    have b3 : upsilonUpperBlock 100000000 3680 3 = 108843538 := upsilonUpperBlock_step b2 h3683
    have b4 : upsilonUpperBlock 100000000 3680 4 = 108843538 := upsilonUpperBlock_step b3 h3684
    have b5 : upsilonUpperBlock 100000000 3680 5 = 294298084 := upsilonUpperBlock_step b4 h3685
    have b6 : upsilonUpperBlock 100000000 3680 6 = 294298084 := upsilonUpperBlock_step b5 h3686
    have b7 : upsilonUpperBlock 100000000 3680 7 = 494623817 := upsilonUpperBlock_step b6 h3687
    have b8 : upsilonUpperBlock 100000000 3680 8 = 494623817 := upsilonUpperBlock_step b7 h3688
    have b9 : upsilonUpperBlock 100000000 3680 9 = 654623818 := upsilonUpperBlock_step b8 h3689
    have b10 : upsilonUpperBlock 100000000 3680 10 = 654623818 := upsilonUpperBlock_step b9 h3690
    have b11 : upsilonUpperBlock 100000000 3680 11 = 754678019 := upsilonUpperBlock_step b10 h3691
    have b12 : upsilonUpperBlock 100000000 3680 12 = 754678019 := upsilonUpperBlock_step b11 h3692
    have b13 : upsilonUpperBlock 100000000 3680 13 = 955003223 := upsilonUpperBlock_step b12 h3693
    have b14 : upsilonUpperBlock 100000000 3680 14 = 955003223 := upsilonUpperBlock_step b13 h3694
    have b15 : upsilonUpperBlock 100000000 3680 15 = 1105409728 := upsilonUpperBlock_step b14 h3695
    have b16 : upsilonUpperBlock 100000000 3680 16 = 1105409728 := upsilonUpperBlock_step b15 h3696
    have b17 : upsilonUpperBlock 100000000 3680 17 = 1205463841 := upsilonUpperBlock_step b16 h3697
    have b18 : upsilonUpperBlock 100000000 3680 18 = 1205463841 := upsilonUpperBlock_step b17 h3698
    have b19 : upsilonUpperBlock 100000000 3680 19 = 1205463841 := upsilonUpperBlock_step b18 h3699
    have b20 : upsilonUpperBlock 100000000 3680 20 = 1205463841 := upsilonUpperBlock_step b19 h3700
    have b21 : upsilonUpperBlock 100000000 3680 21 = 1305517896 := upsilonUpperBlock_step b20 h3701
    have b22 : upsilonUpperBlock 100000000 3680 22 = 1305517896 := upsilonUpperBlock_step b21 h3702
    have b23 : upsilonUpperBlock 100000000 3680 23 = 1305517896 := upsilonUpperBlock_step b22 h3703
    have b24 : upsilonUpperBlock 100000000 3680 24 = 1305517896 := upsilonUpperBlock_step b23 h3704
    have b25 : upsilonUpperBlock 100000000 3680 25 = 1694406785 := upsilonUpperBlock_step b24 h3705
    have b26 : upsilonUpperBlock 100000000 3680 26 = 1694406785 := upsilonUpperBlock_step b25 h3706
    have b27 : upsilonUpperBlock 100000000 3680 27 = 1815121071 := upsilonUpperBlock_step b26 h3707
    have b28 : upsilonUpperBlock 100000000 3680 28 = 1815121071 := upsilonUpperBlock_step b27 h3708
    have b29 : upsilonUpperBlock 100000000 3680 29 = 1915175009 := upsilonUpperBlock_step b28 h3709
    have b30 : upsilonUpperBlock 100000000 3680 30 = 1915175009 := upsilonUpperBlock_step b29 h3710
    have b31 : upsilonUpperBlock 100000000 3680 31 = 2115498634 := upsilonUpperBlock_step b30 h3711
    have b32 : upsilonUpperBlock 100000000 3680 32 = 2115498634 := upsilonUpperBlock_step b31 h3712
    exact b32
  ·
    have h3713 : upsilonUpperTerm 100000000 3713 = 107023412 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3714 : upsilonUpperTerm 100000000 3714 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3715 : upsilonUpperTerm 100000000 3715 = 150404313 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3716 : upsilonUpperTerm 100000000 3716 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3717 : upsilonUpperTerm 100000000 3717 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3718 : upsilonUpperTerm 100000000 3718 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3719 : upsilonUpperTerm 100000000 3719 = 100053793 := by
      rw [upsilonUpperTerm_of_factors _ _ [3719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3720 : upsilonUpperTerm 100000000 3720 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3721 : upsilonUpperTerm 100000000 3721 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [61,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3722 : upsilonUpperTerm 100000000 3722 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3712 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3712 1 = 107023412 := upsilonUpperBlock_step b0 h3713
    have b2 : upsilonUpperBlock 100000000 3712 2 = 107023412 := upsilonUpperBlock_step b1 h3714
    have b3 : upsilonUpperBlock 100000000 3712 3 = 257427725 := upsilonUpperBlock_step b2 h3715
    have b4 : upsilonUpperBlock 100000000 3712 4 = 257427725 := upsilonUpperBlock_step b3 h3716
    have b5 : upsilonUpperBlock 100000000 3712 5 = 257427725 := upsilonUpperBlock_step b4 h3717
    have b6 : upsilonUpperBlock 100000000 3712 6 = 257427725 := upsilonUpperBlock_step b5 h3718
    have b7 : upsilonUpperBlock 100000000 3712 7 = 357481518 := upsilonUpperBlock_step b6 h3719
    have b8 : upsilonUpperBlock 100000000 3712 8 = 357481518 := upsilonUpperBlock_step b7 h3720
    have b9 : upsilonUpperBlock 100000000 3712 9 = 357481518 := upsilonUpperBlock_step b8 h3721
    have b10 : upsilonUpperBlock 100000000 3712 10 = 357481518 := upsilonUpperBlock_step b9 h3722
    exact b10

end Subcubic.UpsilonFinite
