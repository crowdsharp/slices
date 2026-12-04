import Subcubic.Wheel210FinitePart22

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_23 :
    wheelScaledBlock 100000000 3601 47 = 281865 ∧
    wheelScaledBlock 100000000 3648 64 = 391931 ∧
    wheelScaledBlock 100000000 3712 64 = 326489 ∧
    wheelScaledBlock 100000000 3776 64 = 408068 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h3602 : wheelScaledTerm 100000000 3602 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3603 : wheelScaledTerm 100000000 3603 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3604 : wheelScaledTerm 100000000 3604 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3605 : wheelScaledTerm 100000000 3605 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3606 : wheelScaledTerm 100000000 3606 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3607 : wheelScaledTerm 100000000 3607 = 27731 := by
      rw [wheelScaledTerm_of_factors _ _ [3607] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3608 : wheelScaledTerm 100000000 3608 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3609 : wheelScaledTerm 100000000 3609 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3610 : wheelScaledTerm 100000000 3610 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3611 : wheelScaledTerm 100000000 3611 = 29137 := by
      rw [wheelScaledTerm_of_factors _ _ [23,157] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3612 : wheelScaledTerm 100000000 3612 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3613 : wheelScaledTerm 100000000 3613 = 27685 := by
      rw [wheelScaledTerm_of_factors _ _ [3613] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3614 : wheelScaledTerm 100000000 3614 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3615 : wheelScaledTerm 100000000 3615 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3616 : wheelScaledTerm 100000000 3616 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3617 : wheelScaledTerm 100000000 3617 = 27654 := by
      rw [wheelScaledTerm_of_factors _ _ [3617] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3618 : wheelScaledTerm 100000000 3618 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3619 : wheelScaledTerm 100000000 3619 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3620 : wheelScaledTerm 100000000 3620 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3621 : wheelScaledTerm 100000000 3621 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3622 : wheelScaledTerm 100000000 3622 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3623 : wheelScaledTerm 100000000 3623 = 27609 := by
      rw [wheelScaledTerm_of_factors _ _ [3623] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3624 : wheelScaledTerm 100000000 3624 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3625 : wheelScaledTerm 100000000 3625 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3626 : wheelScaledTerm 100000000 3626 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3627 : wheelScaledTerm 100000000 3627 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3628 : wheelScaledTerm 100000000 3628 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3629 : wheelScaledTerm 100000000 3629 = 29239 := by
      rw [wheelScaledTerm_of_factors _ _ [19,191] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3630 : wheelScaledTerm 100000000 3630 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3631 : wheelScaledTerm 100000000 3631 = 27548 := by
      rw [wheelScaledTerm_of_factors _ _ [3631] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3632 : wheelScaledTerm 100000000 3632 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3633 : wheelScaledTerm 100000000 3633 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3634 : wheelScaledTerm 100000000 3634 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3635 : wheelScaledTerm 100000000 3635 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3636 : wheelScaledTerm 100000000 3636 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3637 : wheelScaledTerm 100000000 3637 = 27502 := by
      rw [wheelScaledTerm_of_factors _ _ [3637] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3638 : wheelScaledTerm 100000000 3638 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3639 : wheelScaledTerm 100000000 3639 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3640 : wheelScaledTerm 100000000 3640 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3641 : wheelScaledTerm 100000000 3641 = 30303 := by
      rw [wheelScaledTerm_of_factors _ _ [11,331] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3642 : wheelScaledTerm 100000000 3642 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3643 : wheelScaledTerm 100000000 3643 = 27457 := by
      rw [wheelScaledTerm_of_factors _ _ [3643] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3644 : wheelScaledTerm 100000000 3644 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3645 : wheelScaledTerm 100000000 3645 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3646 : wheelScaledTerm 100000000 3646 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3647 : wheelScaledTerm 100000000 3647 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3648 : wheelScaledTerm 100000000 3648 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3601 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3601 1 = 0 := wheelScaledBlock_step b0 h3602
    have b2 : wheelScaledBlock 100000000 3601 2 = 0 := wheelScaledBlock_step b1 h3603
    have b3 : wheelScaledBlock 100000000 3601 3 = 0 := wheelScaledBlock_step b2 h3604
    have b4 : wheelScaledBlock 100000000 3601 4 = 0 := wheelScaledBlock_step b3 h3605
    have b5 : wheelScaledBlock 100000000 3601 5 = 0 := wheelScaledBlock_step b4 h3606
    have b6 : wheelScaledBlock 100000000 3601 6 = 27731 := wheelScaledBlock_step b5 h3607
    have b7 : wheelScaledBlock 100000000 3601 7 = 27731 := wheelScaledBlock_step b6 h3608
    have b8 : wheelScaledBlock 100000000 3601 8 = 27731 := wheelScaledBlock_step b7 h3609
    have b9 : wheelScaledBlock 100000000 3601 9 = 27731 := wheelScaledBlock_step b8 h3610
    have b10 : wheelScaledBlock 100000000 3601 10 = 56868 := wheelScaledBlock_step b9 h3611
    have b11 : wheelScaledBlock 100000000 3601 11 = 56868 := wheelScaledBlock_step b10 h3612
    have b12 : wheelScaledBlock 100000000 3601 12 = 84553 := wheelScaledBlock_step b11 h3613
    have b13 : wheelScaledBlock 100000000 3601 13 = 84553 := wheelScaledBlock_step b12 h3614
    have b14 : wheelScaledBlock 100000000 3601 14 = 84553 := wheelScaledBlock_step b13 h3615
    have b15 : wheelScaledBlock 100000000 3601 15 = 84553 := wheelScaledBlock_step b14 h3616
    have b16 : wheelScaledBlock 100000000 3601 16 = 112207 := wheelScaledBlock_step b15 h3617
    have b17 : wheelScaledBlock 100000000 3601 17 = 112207 := wheelScaledBlock_step b16 h3618
    have b18 : wheelScaledBlock 100000000 3601 18 = 112207 := wheelScaledBlock_step b17 h3619
    have b19 : wheelScaledBlock 100000000 3601 19 = 112207 := wheelScaledBlock_step b18 h3620
    have b20 : wheelScaledBlock 100000000 3601 20 = 112207 := wheelScaledBlock_step b19 h3621
    have b21 : wheelScaledBlock 100000000 3601 21 = 112207 := wheelScaledBlock_step b20 h3622
    have b22 : wheelScaledBlock 100000000 3601 22 = 139816 := wheelScaledBlock_step b21 h3623
    have b23 : wheelScaledBlock 100000000 3601 23 = 139816 := wheelScaledBlock_step b22 h3624
    have b24 : wheelScaledBlock 100000000 3601 24 = 139816 := wheelScaledBlock_step b23 h3625
    have b25 : wheelScaledBlock 100000000 3601 25 = 139816 := wheelScaledBlock_step b24 h3626
    have b26 : wheelScaledBlock 100000000 3601 26 = 139816 := wheelScaledBlock_step b25 h3627
    have b27 : wheelScaledBlock 100000000 3601 27 = 139816 := wheelScaledBlock_step b26 h3628
    have b28 : wheelScaledBlock 100000000 3601 28 = 169055 := wheelScaledBlock_step b27 h3629
    have b29 : wheelScaledBlock 100000000 3601 29 = 169055 := wheelScaledBlock_step b28 h3630
    have b30 : wheelScaledBlock 100000000 3601 30 = 196603 := wheelScaledBlock_step b29 h3631
    have b31 : wheelScaledBlock 100000000 3601 31 = 196603 := wheelScaledBlock_step b30 h3632
    have b32 : wheelScaledBlock 100000000 3601 32 = 196603 := wheelScaledBlock_step b31 h3633
    have b33 : wheelScaledBlock 100000000 3601 33 = 196603 := wheelScaledBlock_step b32 h3634
    have b34 : wheelScaledBlock 100000000 3601 34 = 196603 := wheelScaledBlock_step b33 h3635
    have b35 : wheelScaledBlock 100000000 3601 35 = 196603 := wheelScaledBlock_step b34 h3636
    have b36 : wheelScaledBlock 100000000 3601 36 = 224105 := wheelScaledBlock_step b35 h3637
    have b37 : wheelScaledBlock 100000000 3601 37 = 224105 := wheelScaledBlock_step b36 h3638
    have b38 : wheelScaledBlock 100000000 3601 38 = 224105 := wheelScaledBlock_step b37 h3639
    have b39 : wheelScaledBlock 100000000 3601 39 = 224105 := wheelScaledBlock_step b38 h3640
    have b40 : wheelScaledBlock 100000000 3601 40 = 254408 := wheelScaledBlock_step b39 h3641
    have b41 : wheelScaledBlock 100000000 3601 41 = 254408 := wheelScaledBlock_step b40 h3642
    have b42 : wheelScaledBlock 100000000 3601 42 = 281865 := wheelScaledBlock_step b41 h3643
    have b43 : wheelScaledBlock 100000000 3601 43 = 281865 := wheelScaledBlock_step b42 h3644
    have b44 : wheelScaledBlock 100000000 3601 44 = 281865 := wheelScaledBlock_step b43 h3645
    have b45 : wheelScaledBlock 100000000 3601 45 = 281865 := wheelScaledBlock_step b44 h3646
    have b46 : wheelScaledBlock 100000000 3601 46 = 281865 := wheelScaledBlock_step b45 h3647
    have b47 : wheelScaledBlock 100000000 3601 47 = 281865 := wheelScaledBlock_step b46 h3648
    exact b47
  ·
    have h3649 : wheelScaledTerm 100000000 3649 = 28409 := by
      rw [wheelScaledTerm_of_factors _ _ [41,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3650 : wheelScaledTerm 100000000 3650 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3651 : wheelScaledTerm 100000000 3651 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3652 : wheelScaledTerm 100000000 3652 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3653 : wheelScaledTerm 100000000 3653 = 29761 := by
      rw [wheelScaledTerm_of_factors _ _ [13,281] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3654 : wheelScaledTerm 100000000 3654 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3655 : wheelScaledTerm 100000000 3655 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3656 : wheelScaledTerm 100000000 3656 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3657 : wheelScaledTerm 100000000 3657 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3658 : wheelScaledTerm 100000000 3658 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3659 : wheelScaledTerm 100000000 3659 = 27337 := by
      rw [wheelScaledTerm_of_factors _ _ [3659] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3660 : wheelScaledTerm 100000000 3660 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3661 : wheelScaledTerm 100000000 3661 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3662 : wheelScaledTerm 100000000 3662 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3663 : wheelScaledTerm 100000000 3663 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3664 : wheelScaledTerm 100000000 3664 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3665 : wheelScaledTerm 100000000 3665 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3666 : wheelScaledTerm 100000000 3666 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3667 : wheelScaledTerm 100000000 3667 = 28935 := by
      rw [wheelScaledTerm_of_factors _ _ [19,193] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3668 : wheelScaledTerm 100000000 3668 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3669 : wheelScaledTerm 100000000 3669 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3670 : wheelScaledTerm 100000000 3670 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3671 : wheelScaledTerm 100000000 3671 = 27247 := by
      rw [wheelScaledTerm_of_factors _ _ [3671] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3672 : wheelScaledTerm 100000000 3672 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3673 : wheelScaledTerm 100000000 3673 = 27233 := by
      rw [wheelScaledTerm_of_factors _ _ [3673] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3674 : wheelScaledTerm 100000000 3674 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3675 : wheelScaledTerm 100000000 3675 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3676 : wheelScaledTerm 100000000 3676 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3677 : wheelScaledTerm 100000000 3677 = 27203 := by
      rw [wheelScaledTerm_of_factors _ _ [3677] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3678 : wheelScaledTerm 100000000 3678 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3679 : wheelScaledTerm 100000000 3679 = 29550 := by
      rw [wheelScaledTerm_of_factors _ _ [13,283] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3680 : wheelScaledTerm 100000000 3680 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3681 : wheelScaledTerm 100000000 3681 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3682 : wheelScaledTerm 100000000 3682 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3683 : wheelScaledTerm 100000000 3683 = 28344 := by
      rw [wheelScaledTerm_of_factors _ _ [29,127] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3684 : wheelScaledTerm 100000000 3684 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3685 : wheelScaledTerm 100000000 3685 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3686 : wheelScaledTerm 100000000 3686 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3687 : wheelScaledTerm 100000000 3687 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3688 : wheelScaledTerm 100000000 3688 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3689 : wheelScaledTerm 100000000 3689 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3690 : wheelScaledTerm 100000000 3690 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3691 : wheelScaledTerm 100000000 3691 = 27100 := by
      rw [wheelScaledTerm_of_factors _ _ [3691] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3692 : wheelScaledTerm 100000000 3692 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3693 : wheelScaledTerm 100000000 3693 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3694 : wheelScaledTerm 100000000 3694 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3695 : wheelScaledTerm 100000000 3695 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3696 : wheelScaledTerm 100000000 3696 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3697 : wheelScaledTerm 100000000 3697 = 27056 := by
      rw [wheelScaledTerm_of_factors _ _ [3697] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3698 : wheelScaledTerm 100000000 3698 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3699 : wheelScaledTerm 100000000 3699 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3700 : wheelScaledTerm 100000000 3700 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3701 : wheelScaledTerm 100000000 3701 = 27027 := by
      rw [wheelScaledTerm_of_factors _ _ [3701] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3702 : wheelScaledTerm 100000000 3702 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3703 : wheelScaledTerm 100000000 3703 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3704 : wheelScaledTerm 100000000 3704 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3705 : wheelScaledTerm 100000000 3705 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3706 : wheelScaledTerm 100000000 3706 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3707 : wheelScaledTerm 100000000 3707 = 29761 := by
      rw [wheelScaledTerm_of_factors _ _ [11,337] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3708 : wheelScaledTerm 100000000 3708 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3709 : wheelScaledTerm 100000000 3709 = 26968 := by
      rw [wheelScaledTerm_of_factors _ _ [3709] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3710 : wheelScaledTerm 100000000 3710 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3711 : wheelScaledTerm 100000000 3711 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3712 : wheelScaledTerm 100000000 3712 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3648 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3648 1 = 28409 := wheelScaledBlock_step b0 h3649
    have b2 : wheelScaledBlock 100000000 3648 2 = 28409 := wheelScaledBlock_step b1 h3650
    have b3 : wheelScaledBlock 100000000 3648 3 = 28409 := wheelScaledBlock_step b2 h3651
    have b4 : wheelScaledBlock 100000000 3648 4 = 28409 := wheelScaledBlock_step b3 h3652
    have b5 : wheelScaledBlock 100000000 3648 5 = 58170 := wheelScaledBlock_step b4 h3653
    have b6 : wheelScaledBlock 100000000 3648 6 = 58170 := wheelScaledBlock_step b5 h3654
    have b7 : wheelScaledBlock 100000000 3648 7 = 58170 := wheelScaledBlock_step b6 h3655
    have b8 : wheelScaledBlock 100000000 3648 8 = 58170 := wheelScaledBlock_step b7 h3656
    have b9 : wheelScaledBlock 100000000 3648 9 = 58170 := wheelScaledBlock_step b8 h3657
    have b10 : wheelScaledBlock 100000000 3648 10 = 58170 := wheelScaledBlock_step b9 h3658
    have b11 : wheelScaledBlock 100000000 3648 11 = 85507 := wheelScaledBlock_step b10 h3659
    have b12 : wheelScaledBlock 100000000 3648 12 = 85507 := wheelScaledBlock_step b11 h3660
    have b13 : wheelScaledBlock 100000000 3648 13 = 85507 := wheelScaledBlock_step b12 h3661
    have b14 : wheelScaledBlock 100000000 3648 14 = 85507 := wheelScaledBlock_step b13 h3662
    have b15 : wheelScaledBlock 100000000 3648 15 = 85507 := wheelScaledBlock_step b14 h3663
    have b16 : wheelScaledBlock 100000000 3648 16 = 85507 := wheelScaledBlock_step b15 h3664
    have b17 : wheelScaledBlock 100000000 3648 17 = 85507 := wheelScaledBlock_step b16 h3665
    have b18 : wheelScaledBlock 100000000 3648 18 = 85507 := wheelScaledBlock_step b17 h3666
    have b19 : wheelScaledBlock 100000000 3648 19 = 114442 := wheelScaledBlock_step b18 h3667
    have b20 : wheelScaledBlock 100000000 3648 20 = 114442 := wheelScaledBlock_step b19 h3668
    have b21 : wheelScaledBlock 100000000 3648 21 = 114442 := wheelScaledBlock_step b20 h3669
    have b22 : wheelScaledBlock 100000000 3648 22 = 114442 := wheelScaledBlock_step b21 h3670
    have b23 : wheelScaledBlock 100000000 3648 23 = 141689 := wheelScaledBlock_step b22 h3671
    have b24 : wheelScaledBlock 100000000 3648 24 = 141689 := wheelScaledBlock_step b23 h3672
    have b25 : wheelScaledBlock 100000000 3648 25 = 168922 := wheelScaledBlock_step b24 h3673
    have b26 : wheelScaledBlock 100000000 3648 26 = 168922 := wheelScaledBlock_step b25 h3674
    have b27 : wheelScaledBlock 100000000 3648 27 = 168922 := wheelScaledBlock_step b26 h3675
    have b28 : wheelScaledBlock 100000000 3648 28 = 168922 := wheelScaledBlock_step b27 h3676
    have b29 : wheelScaledBlock 100000000 3648 29 = 196125 := wheelScaledBlock_step b28 h3677
    have b30 : wheelScaledBlock 100000000 3648 30 = 196125 := wheelScaledBlock_step b29 h3678
    have b31 : wheelScaledBlock 100000000 3648 31 = 225675 := wheelScaledBlock_step b30 h3679
    have b32 : wheelScaledBlock 100000000 3648 32 = 225675 := wheelScaledBlock_step b31 h3680
    have b33 : wheelScaledBlock 100000000 3648 33 = 225675 := wheelScaledBlock_step b32 h3681
    have b34 : wheelScaledBlock 100000000 3648 34 = 225675 := wheelScaledBlock_step b33 h3682
    have b35 : wheelScaledBlock 100000000 3648 35 = 254019 := wheelScaledBlock_step b34 h3683
    have b36 : wheelScaledBlock 100000000 3648 36 = 254019 := wheelScaledBlock_step b35 h3684
    have b37 : wheelScaledBlock 100000000 3648 37 = 254019 := wheelScaledBlock_step b36 h3685
    have b38 : wheelScaledBlock 100000000 3648 38 = 254019 := wheelScaledBlock_step b37 h3686
    have b39 : wheelScaledBlock 100000000 3648 39 = 254019 := wheelScaledBlock_step b38 h3687
    have b40 : wheelScaledBlock 100000000 3648 40 = 254019 := wheelScaledBlock_step b39 h3688
    have b41 : wheelScaledBlock 100000000 3648 41 = 254019 := wheelScaledBlock_step b40 h3689
    have b42 : wheelScaledBlock 100000000 3648 42 = 254019 := wheelScaledBlock_step b41 h3690
    have b43 : wheelScaledBlock 100000000 3648 43 = 281119 := wheelScaledBlock_step b42 h3691
    have b44 : wheelScaledBlock 100000000 3648 44 = 281119 := wheelScaledBlock_step b43 h3692
    have b45 : wheelScaledBlock 100000000 3648 45 = 281119 := wheelScaledBlock_step b44 h3693
    have b46 : wheelScaledBlock 100000000 3648 46 = 281119 := wheelScaledBlock_step b45 h3694
    have b47 : wheelScaledBlock 100000000 3648 47 = 281119 := wheelScaledBlock_step b46 h3695
    have b48 : wheelScaledBlock 100000000 3648 48 = 281119 := wheelScaledBlock_step b47 h3696
    have b49 : wheelScaledBlock 100000000 3648 49 = 308175 := wheelScaledBlock_step b48 h3697
    have b50 : wheelScaledBlock 100000000 3648 50 = 308175 := wheelScaledBlock_step b49 h3698
    have b51 : wheelScaledBlock 100000000 3648 51 = 308175 := wheelScaledBlock_step b50 h3699
    have b52 : wheelScaledBlock 100000000 3648 52 = 308175 := wheelScaledBlock_step b51 h3700
    have b53 : wheelScaledBlock 100000000 3648 53 = 335202 := wheelScaledBlock_step b52 h3701
    have b54 : wheelScaledBlock 100000000 3648 54 = 335202 := wheelScaledBlock_step b53 h3702
    have b55 : wheelScaledBlock 100000000 3648 55 = 335202 := wheelScaledBlock_step b54 h3703
    have b56 : wheelScaledBlock 100000000 3648 56 = 335202 := wheelScaledBlock_step b55 h3704
    have b57 : wheelScaledBlock 100000000 3648 57 = 335202 := wheelScaledBlock_step b56 h3705
    have b58 : wheelScaledBlock 100000000 3648 58 = 335202 := wheelScaledBlock_step b57 h3706
    have b59 : wheelScaledBlock 100000000 3648 59 = 364963 := wheelScaledBlock_step b58 h3707
    have b60 : wheelScaledBlock 100000000 3648 60 = 364963 := wheelScaledBlock_step b59 h3708
    have b61 : wheelScaledBlock 100000000 3648 61 = 391931 := wheelScaledBlock_step b60 h3709
    have b62 : wheelScaledBlock 100000000 3648 62 = 391931 := wheelScaledBlock_step b61 h3710
    have b63 : wheelScaledBlock 100000000 3648 63 = 391931 := wheelScaledBlock_step b62 h3711
    have b64 : wheelScaledBlock 100000000 3648 64 = 391931 := wheelScaledBlock_step b63 h3712
    exact b64
  ·
    have h3713 : wheelScaledTerm 100000000 3713 = 27870 := by
      rw [wheelScaledTerm_of_factors _ _ [47,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3714 : wheelScaledTerm 100000000 3714 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3715 : wheelScaledTerm 100000000 3715 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3716 : wheelScaledTerm 100000000 3716 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3717 : wheelScaledTerm 100000000 3717 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3718 : wheelScaledTerm 100000000 3718 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3719 : wheelScaledTerm 100000000 3719 = 26896 := by
      rw [wheelScaledTerm_of_factors _ _ [3719] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3720 : wheelScaledTerm 100000000 3720 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3721 : wheelScaledTerm 100000000 3721 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [61,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3722 : wheelScaledTerm 100000000 3722 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3723 : wheelScaledTerm 100000000 3723 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3724 : wheelScaledTerm 100000000 3724 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3725 : wheelScaledTerm 100000000 3725 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3726 : wheelScaledTerm 100000000 3726 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3727 : wheelScaledTerm 100000000 3727 = 26838 := by
      rw [wheelScaledTerm_of_factors _ _ [3727] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3728 : wheelScaledTerm 100000000 3728 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3729 : wheelScaledTerm 100000000 3729 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3730 : wheelScaledTerm 100000000 3730 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3731 : wheelScaledTerm 100000000 3731 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3732 : wheelScaledTerm 100000000 3732 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3733 : wheelScaledTerm 100000000 3733 = 26795 := by
      rw [wheelScaledTerm_of_factors _ _ [3733] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3734 : wheelScaledTerm 100000000 3734 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3735 : wheelScaledTerm 100000000 3735 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3736 : wheelScaledTerm 100000000 3736 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3737 : wheelScaledTerm 100000000 3737 = 27777 := by
      rw [wheelScaledTerm_of_factors _ _ [37,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3738 : wheelScaledTerm 100000000 3738 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3739 : wheelScaledTerm 100000000 3739 = 26752 := by
      rw [wheelScaledTerm_of_factors _ _ [3739] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3740 : wheelScaledTerm 100000000 3740 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3741 : wheelScaledTerm 100000000 3741 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3742 : wheelScaledTerm 100000000 3742 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3743 : wheelScaledTerm 100000000 3743 = 28344 := by
      rw [wheelScaledTerm_of_factors _ _ [19,197] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3744 : wheelScaledTerm 100000000 3744 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3745 : wheelScaledTerm 100000000 3745 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3746 : wheelScaledTerm 100000000 3746 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3747 : wheelScaledTerm 100000000 3747 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3748 : wheelScaledTerm 100000000 3748 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3749 : wheelScaledTerm 100000000 3749 = 28058 := by
      rw [wheelScaledTerm_of_factors _ _ [23,163] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3750 : wheelScaledTerm 100000000 3750 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3751 : wheelScaledTerm 100000000 3751 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,11,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3752 : wheelScaledTerm 100000000 3752 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3753 : wheelScaledTerm 100000000 3753 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3754 : wheelScaledTerm 100000000 3754 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3755 : wheelScaledTerm 100000000 3755 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3756 : wheelScaledTerm 100000000 3756 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3757 : wheelScaledTerm 100000000 3757 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [13,17,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3758 : wheelScaledTerm 100000000 3758 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3759 : wheelScaledTerm 100000000 3759 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3760 : wheelScaledTerm 100000000 3760 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3761 : wheelScaledTerm 100000000 3761 = 26595 := by
      rw [wheelScaledTerm_of_factors _ _ [3761] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3762 : wheelScaledTerm 100000000 3762 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3763 : wheelScaledTerm 100000000 3763 = 27472 := by
      rw [wheelScaledTerm_of_factors _ _ [53,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3764 : wheelScaledTerm 100000000 3764 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3765 : wheelScaledTerm 100000000 3765 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3766 : wheelScaledTerm 100000000 3766 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3767 : wheelScaledTerm 100000000 3767 = 26553 := by
      rw [wheelScaledTerm_of_factors _ _ [3767] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3768 : wheelScaledTerm 100000000 3768 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3769 : wheelScaledTerm 100000000 3769 = 26539 := by
      rw [wheelScaledTerm_of_factors _ _ [3769] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3770 : wheelScaledTerm 100000000 3770 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3771 : wheelScaledTerm 100000000 3771 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3772 : wheelScaledTerm 100000000 3772 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3773 : wheelScaledTerm 100000000 3773 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3774 : wheelScaledTerm 100000000 3774 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3775 : wheelScaledTerm 100000000 3775 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3776 : wheelScaledTerm 100000000 3776 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3712 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3712 1 = 27870 := wheelScaledBlock_step b0 h3713
    have b2 : wheelScaledBlock 100000000 3712 2 = 27870 := wheelScaledBlock_step b1 h3714
    have b3 : wheelScaledBlock 100000000 3712 3 = 27870 := wheelScaledBlock_step b2 h3715
    have b4 : wheelScaledBlock 100000000 3712 4 = 27870 := wheelScaledBlock_step b3 h3716
    have b5 : wheelScaledBlock 100000000 3712 5 = 27870 := wheelScaledBlock_step b4 h3717
    have b6 : wheelScaledBlock 100000000 3712 6 = 27870 := wheelScaledBlock_step b5 h3718
    have b7 : wheelScaledBlock 100000000 3712 7 = 54766 := wheelScaledBlock_step b6 h3719
    have b8 : wheelScaledBlock 100000000 3712 8 = 54766 := wheelScaledBlock_step b7 h3720
    have b9 : wheelScaledBlock 100000000 3712 9 = 54766 := wheelScaledBlock_step b8 h3721
    have b10 : wheelScaledBlock 100000000 3712 10 = 54766 := wheelScaledBlock_step b9 h3722
    have b11 : wheelScaledBlock 100000000 3712 11 = 54766 := wheelScaledBlock_step b10 h3723
    have b12 : wheelScaledBlock 100000000 3712 12 = 54766 := wheelScaledBlock_step b11 h3724
    have b13 : wheelScaledBlock 100000000 3712 13 = 54766 := wheelScaledBlock_step b12 h3725
    have b14 : wheelScaledBlock 100000000 3712 14 = 54766 := wheelScaledBlock_step b13 h3726
    have b15 : wheelScaledBlock 100000000 3712 15 = 81604 := wheelScaledBlock_step b14 h3727
    have b16 : wheelScaledBlock 100000000 3712 16 = 81604 := wheelScaledBlock_step b15 h3728
    have b17 : wheelScaledBlock 100000000 3712 17 = 81604 := wheelScaledBlock_step b16 h3729
    have b18 : wheelScaledBlock 100000000 3712 18 = 81604 := wheelScaledBlock_step b17 h3730
    have b19 : wheelScaledBlock 100000000 3712 19 = 81604 := wheelScaledBlock_step b18 h3731
    have b20 : wheelScaledBlock 100000000 3712 20 = 81604 := wheelScaledBlock_step b19 h3732
    have b21 : wheelScaledBlock 100000000 3712 21 = 108399 := wheelScaledBlock_step b20 h3733
    have b22 : wheelScaledBlock 100000000 3712 22 = 108399 := wheelScaledBlock_step b21 h3734
    have b23 : wheelScaledBlock 100000000 3712 23 = 108399 := wheelScaledBlock_step b22 h3735
    have b24 : wheelScaledBlock 100000000 3712 24 = 108399 := wheelScaledBlock_step b23 h3736
    have b25 : wheelScaledBlock 100000000 3712 25 = 136176 := wheelScaledBlock_step b24 h3737
    have b26 : wheelScaledBlock 100000000 3712 26 = 136176 := wheelScaledBlock_step b25 h3738
    have b27 : wheelScaledBlock 100000000 3712 27 = 162928 := wheelScaledBlock_step b26 h3739
    have b28 : wheelScaledBlock 100000000 3712 28 = 162928 := wheelScaledBlock_step b27 h3740
    have b29 : wheelScaledBlock 100000000 3712 29 = 162928 := wheelScaledBlock_step b28 h3741
    have b30 : wheelScaledBlock 100000000 3712 30 = 162928 := wheelScaledBlock_step b29 h3742
    have b31 : wheelScaledBlock 100000000 3712 31 = 191272 := wheelScaledBlock_step b30 h3743
    have b32 : wheelScaledBlock 100000000 3712 32 = 191272 := wheelScaledBlock_step b31 h3744
    have b33 : wheelScaledBlock 100000000 3712 33 = 191272 := wheelScaledBlock_step b32 h3745
    have b34 : wheelScaledBlock 100000000 3712 34 = 191272 := wheelScaledBlock_step b33 h3746
    have b35 : wheelScaledBlock 100000000 3712 35 = 191272 := wheelScaledBlock_step b34 h3747
    have b36 : wheelScaledBlock 100000000 3712 36 = 191272 := wheelScaledBlock_step b35 h3748
    have b37 : wheelScaledBlock 100000000 3712 37 = 219330 := wheelScaledBlock_step b36 h3749
    have b38 : wheelScaledBlock 100000000 3712 38 = 219330 := wheelScaledBlock_step b37 h3750
    have b39 : wheelScaledBlock 100000000 3712 39 = 219330 := wheelScaledBlock_step b38 h3751
    have b40 : wheelScaledBlock 100000000 3712 40 = 219330 := wheelScaledBlock_step b39 h3752
    have b41 : wheelScaledBlock 100000000 3712 41 = 219330 := wheelScaledBlock_step b40 h3753
    have b42 : wheelScaledBlock 100000000 3712 42 = 219330 := wheelScaledBlock_step b41 h3754
    have b43 : wheelScaledBlock 100000000 3712 43 = 219330 := wheelScaledBlock_step b42 h3755
    have b44 : wheelScaledBlock 100000000 3712 44 = 219330 := wheelScaledBlock_step b43 h3756
    have b45 : wheelScaledBlock 100000000 3712 45 = 219330 := wheelScaledBlock_step b44 h3757
    have b46 : wheelScaledBlock 100000000 3712 46 = 219330 := wheelScaledBlock_step b45 h3758
    have b47 : wheelScaledBlock 100000000 3712 47 = 219330 := wheelScaledBlock_step b46 h3759
    have b48 : wheelScaledBlock 100000000 3712 48 = 219330 := wheelScaledBlock_step b47 h3760
    have b49 : wheelScaledBlock 100000000 3712 49 = 245925 := wheelScaledBlock_step b48 h3761
    have b50 : wheelScaledBlock 100000000 3712 50 = 245925 := wheelScaledBlock_step b49 h3762
    have b51 : wheelScaledBlock 100000000 3712 51 = 273397 := wheelScaledBlock_step b50 h3763
    have b52 : wheelScaledBlock 100000000 3712 52 = 273397 := wheelScaledBlock_step b51 h3764
    have b53 : wheelScaledBlock 100000000 3712 53 = 273397 := wheelScaledBlock_step b52 h3765
    have b54 : wheelScaledBlock 100000000 3712 54 = 273397 := wheelScaledBlock_step b53 h3766
    have b55 : wheelScaledBlock 100000000 3712 55 = 299950 := wheelScaledBlock_step b54 h3767
    have b56 : wheelScaledBlock 100000000 3712 56 = 299950 := wheelScaledBlock_step b55 h3768
    have b57 : wheelScaledBlock 100000000 3712 57 = 326489 := wheelScaledBlock_step b56 h3769
    have b58 : wheelScaledBlock 100000000 3712 58 = 326489 := wheelScaledBlock_step b57 h3770
    have b59 : wheelScaledBlock 100000000 3712 59 = 326489 := wheelScaledBlock_step b58 h3771
    have b60 : wheelScaledBlock 100000000 3712 60 = 326489 := wheelScaledBlock_step b59 h3772
    have b61 : wheelScaledBlock 100000000 3712 61 = 326489 := wheelScaledBlock_step b60 h3773
    have b62 : wheelScaledBlock 100000000 3712 62 = 326489 := wheelScaledBlock_step b61 h3774
    have b63 : wheelScaledBlock 100000000 3712 63 = 326489 := wheelScaledBlock_step b62 h3775
    have b64 : wheelScaledBlock 100000000 3712 64 = 326489 := wheelScaledBlock_step b63 h3776
    exact b64
  ·
    have h3777 : wheelScaledTerm 100000000 3777 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3778 : wheelScaledTerm 100000000 3778 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3779 : wheelScaledTerm 100000000 3779 = 26469 := by
      rw [wheelScaledTerm_of_factors _ _ [3779] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3780 : wheelScaledTerm 100000000 3780 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3781 : wheelScaledTerm 100000000 3781 = 28058 := by
      rw [wheelScaledTerm_of_factors _ _ [19,199] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3782 : wheelScaledTerm 100000000 3782 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3783 : wheelScaledTerm 100000000 3783 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3784 : wheelScaledTerm 100000000 3784 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3785 : wheelScaledTerm 100000000 3785 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3786 : wheelScaledTerm 100000000 3786 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3787 : wheelScaledTerm 100000000 3787 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3788 : wheelScaledTerm 100000000 3788 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3789 : wheelScaledTerm 100000000 3789 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3790 : wheelScaledTerm 100000000 3790 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3791 : wheelScaledTerm 100000000 3791 = 28153 := by
      rw [wheelScaledTerm_of_factors _ _ [17,223] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3792 : wheelScaledTerm 100000000 3792 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3793 : wheelScaledTerm 100000000 3793 = 26371 := by
      rw [wheelScaledTerm_of_factors _ _ [3793] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3794 : wheelScaledTerm 100000000 3794 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3795 : wheelScaledTerm 100000000 3795 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3796 : wheelScaledTerm 100000000 3796 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3797 : wheelScaledTerm 100000000 3797 = 26343 := by
      rw [wheelScaledTerm_of_factors _ _ [3797] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3798 : wheelScaledTerm 100000000 3798 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3799 : wheelScaledTerm 100000000 3799 = 27472 := by
      rw [wheelScaledTerm_of_factors _ _ [29,131] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3800 : wheelScaledTerm 100000000 3800 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3801 : wheelScaledTerm 100000000 3801 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3802 : wheelScaledTerm 100000000 3802 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3803 : wheelScaledTerm 100000000 3803 = 26301 := by
      rw [wheelScaledTerm_of_factors _ _ [3803] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3804 : wheelScaledTerm 100000000 3804 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3805 : wheelScaledTerm 100000000 3805 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3806 : wheelScaledTerm 100000000 3806 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3807 : wheelScaledTerm 100000000 3807 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3808 : wheelScaledTerm 100000000 3808 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3809 : wheelScaledTerm 100000000 3809 = 28538 := by
      rw [wheelScaledTerm_of_factors _ _ [13,293] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3810 : wheelScaledTerm 100000000 3810 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3811 : wheelScaledTerm 100000000 3811 = 27233 := by
      rw [wheelScaledTerm_of_factors _ _ [37,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3812 : wheelScaledTerm 100000000 3812 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3813 : wheelScaledTerm 100000000 3813 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3814 : wheelScaledTerm 100000000 3814 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3815 : wheelScaledTerm 100000000 3815 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3816 : wheelScaledTerm 100000000 3816 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3817 : wheelScaledTerm 100000000 3817 = 28901 := by
      rw [wheelScaledTerm_of_factors _ _ [11,347] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3818 : wheelScaledTerm 100000000 3818 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3819 : wheelScaledTerm 100000000 3819 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3820 : wheelScaledTerm 100000000 3820 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3821 : wheelScaledTerm 100000000 3821 = 26178 := by
      rw [wheelScaledTerm_of_factors _ _ [3821] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3822 : wheelScaledTerm 100000000 3822 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3823 : wheelScaledTerm 100000000 3823 = 26164 := by
      rw [wheelScaledTerm_of_factors _ _ [3823] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3824 : wheelScaledTerm 100000000 3824 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3825 : wheelScaledTerm 100000000 3825 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3826 : wheelScaledTerm 100000000 3826 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3827 : wheelScaledTerm 100000000 3827 = 27056 := by
      rw [wheelScaledTerm_of_factors _ _ [43,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3828 : wheelScaledTerm 100000000 3828 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3829 : wheelScaledTerm 100000000 3829 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3830 : wheelScaledTerm 100000000 3830 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3831 : wheelScaledTerm 100000000 3831 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3832 : wheelScaledTerm 100000000 3832 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3833 : wheelScaledTerm 100000000 3833 = 26096 := by
      rw [wheelScaledTerm_of_factors _ _ [3833] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3834 : wheelScaledTerm 100000000 3834 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3835 : wheelScaledTerm 100000000 3835 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3836 : wheelScaledTerm 100000000 3836 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3837 : wheelScaledTerm 100000000 3837 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3838 : wheelScaledTerm 100000000 3838 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3839 : wheelScaledTerm 100000000 3839 = 28735 := by
      rw [wheelScaledTerm_of_factors _ _ [11,349] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3840 : wheelScaledTerm 100000000 3840 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3776 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3776 1 = 0 := wheelScaledBlock_step b0 h3777
    have b2 : wheelScaledBlock 100000000 3776 2 = 0 := wheelScaledBlock_step b1 h3778
    have b3 : wheelScaledBlock 100000000 3776 3 = 26469 := wheelScaledBlock_step b2 h3779
    have b4 : wheelScaledBlock 100000000 3776 4 = 26469 := wheelScaledBlock_step b3 h3780
    have b5 : wheelScaledBlock 100000000 3776 5 = 54527 := wheelScaledBlock_step b4 h3781
    have b6 : wheelScaledBlock 100000000 3776 6 = 54527 := wheelScaledBlock_step b5 h3782
    have b7 : wheelScaledBlock 100000000 3776 7 = 54527 := wheelScaledBlock_step b6 h3783
    have b8 : wheelScaledBlock 100000000 3776 8 = 54527 := wheelScaledBlock_step b7 h3784
    have b9 : wheelScaledBlock 100000000 3776 9 = 54527 := wheelScaledBlock_step b8 h3785
    have b10 : wheelScaledBlock 100000000 3776 10 = 54527 := wheelScaledBlock_step b9 h3786
    have b11 : wheelScaledBlock 100000000 3776 11 = 54527 := wheelScaledBlock_step b10 h3787
    have b12 : wheelScaledBlock 100000000 3776 12 = 54527 := wheelScaledBlock_step b11 h3788
    have b13 : wheelScaledBlock 100000000 3776 13 = 54527 := wheelScaledBlock_step b12 h3789
    have b14 : wheelScaledBlock 100000000 3776 14 = 54527 := wheelScaledBlock_step b13 h3790
    have b15 : wheelScaledBlock 100000000 3776 15 = 82680 := wheelScaledBlock_step b14 h3791
    have b16 : wheelScaledBlock 100000000 3776 16 = 82680 := wheelScaledBlock_step b15 h3792
    have b17 : wheelScaledBlock 100000000 3776 17 = 109051 := wheelScaledBlock_step b16 h3793
    have b18 : wheelScaledBlock 100000000 3776 18 = 109051 := wheelScaledBlock_step b17 h3794
    have b19 : wheelScaledBlock 100000000 3776 19 = 109051 := wheelScaledBlock_step b18 h3795
    have b20 : wheelScaledBlock 100000000 3776 20 = 109051 := wheelScaledBlock_step b19 h3796
    have b21 : wheelScaledBlock 100000000 3776 21 = 135394 := wheelScaledBlock_step b20 h3797
    have b22 : wheelScaledBlock 100000000 3776 22 = 135394 := wheelScaledBlock_step b21 h3798
    have b23 : wheelScaledBlock 100000000 3776 23 = 162866 := wheelScaledBlock_step b22 h3799
    have b24 : wheelScaledBlock 100000000 3776 24 = 162866 := wheelScaledBlock_step b23 h3800
    have b25 : wheelScaledBlock 100000000 3776 25 = 162866 := wheelScaledBlock_step b24 h3801
    have b26 : wheelScaledBlock 100000000 3776 26 = 162866 := wheelScaledBlock_step b25 h3802
    have b27 : wheelScaledBlock 100000000 3776 27 = 189167 := wheelScaledBlock_step b26 h3803
    have b28 : wheelScaledBlock 100000000 3776 28 = 189167 := wheelScaledBlock_step b27 h3804
    have b29 : wheelScaledBlock 100000000 3776 29 = 189167 := wheelScaledBlock_step b28 h3805
    have b30 : wheelScaledBlock 100000000 3776 30 = 189167 := wheelScaledBlock_step b29 h3806
    have b31 : wheelScaledBlock 100000000 3776 31 = 189167 := wheelScaledBlock_step b30 h3807
    have b32 : wheelScaledBlock 100000000 3776 32 = 189167 := wheelScaledBlock_step b31 h3808
    have b33 : wheelScaledBlock 100000000 3776 33 = 217705 := wheelScaledBlock_step b32 h3809
    have b34 : wheelScaledBlock 100000000 3776 34 = 217705 := wheelScaledBlock_step b33 h3810
    have b35 : wheelScaledBlock 100000000 3776 35 = 244938 := wheelScaledBlock_step b34 h3811
    have b36 : wheelScaledBlock 100000000 3776 36 = 244938 := wheelScaledBlock_step b35 h3812
    have b37 : wheelScaledBlock 100000000 3776 37 = 244938 := wheelScaledBlock_step b36 h3813
    have b38 : wheelScaledBlock 100000000 3776 38 = 244938 := wheelScaledBlock_step b37 h3814
    have b39 : wheelScaledBlock 100000000 3776 39 = 244938 := wheelScaledBlock_step b38 h3815
    have b40 : wheelScaledBlock 100000000 3776 40 = 244938 := wheelScaledBlock_step b39 h3816
    have b41 : wheelScaledBlock 100000000 3776 41 = 273839 := wheelScaledBlock_step b40 h3817
    have b42 : wheelScaledBlock 100000000 3776 42 = 273839 := wheelScaledBlock_step b41 h3818
    have b43 : wheelScaledBlock 100000000 3776 43 = 273839 := wheelScaledBlock_step b42 h3819
    have b44 : wheelScaledBlock 100000000 3776 44 = 273839 := wheelScaledBlock_step b43 h3820
    have b45 : wheelScaledBlock 100000000 3776 45 = 300017 := wheelScaledBlock_step b44 h3821
    have b46 : wheelScaledBlock 100000000 3776 46 = 300017 := wheelScaledBlock_step b45 h3822
    have b47 : wheelScaledBlock 100000000 3776 47 = 326181 := wheelScaledBlock_step b46 h3823
    have b48 : wheelScaledBlock 100000000 3776 48 = 326181 := wheelScaledBlock_step b47 h3824
    have b49 : wheelScaledBlock 100000000 3776 49 = 326181 := wheelScaledBlock_step b48 h3825
    have b50 : wheelScaledBlock 100000000 3776 50 = 326181 := wheelScaledBlock_step b49 h3826
    have b51 : wheelScaledBlock 100000000 3776 51 = 353237 := wheelScaledBlock_step b50 h3827
    have b52 : wheelScaledBlock 100000000 3776 52 = 353237 := wheelScaledBlock_step b51 h3828
    have b53 : wheelScaledBlock 100000000 3776 53 = 353237 := wheelScaledBlock_step b52 h3829
    have b54 : wheelScaledBlock 100000000 3776 54 = 353237 := wheelScaledBlock_step b53 h3830
    have b55 : wheelScaledBlock 100000000 3776 55 = 353237 := wheelScaledBlock_step b54 h3831
    have b56 : wheelScaledBlock 100000000 3776 56 = 353237 := wheelScaledBlock_step b55 h3832
    have b57 : wheelScaledBlock 100000000 3776 57 = 379333 := wheelScaledBlock_step b56 h3833
    have b58 : wheelScaledBlock 100000000 3776 58 = 379333 := wheelScaledBlock_step b57 h3834
    have b59 : wheelScaledBlock 100000000 3776 59 = 379333 := wheelScaledBlock_step b58 h3835
    have b60 : wheelScaledBlock 100000000 3776 60 = 379333 := wheelScaledBlock_step b59 h3836
    have b61 : wheelScaledBlock 100000000 3776 61 = 379333 := wheelScaledBlock_step b60 h3837
    have b62 : wheelScaledBlock 100000000 3776 62 = 379333 := wheelScaledBlock_step b61 h3838
    have b63 : wheelScaledBlock 100000000 3776 63 = 408068 := wheelScaledBlock_step b62 h3839
    have b64 : wheelScaledBlock 100000000 3776 64 = 408068 := wheelScaledBlock_step b63 h3840
    exact b64

end Subcubic.Wheel210.Finite
