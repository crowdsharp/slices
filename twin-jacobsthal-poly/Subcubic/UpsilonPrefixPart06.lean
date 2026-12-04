import Subcubic.UpsilonPrefixPart04

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_06 :
    upsilonUpperBlock 100000000 672 32 = 1903764449 ∧
    upsilonUpperBlock 100000000 704 32 = 1833669060 ∧
    upsilonUpperBlock 100000000 736 32 = 2044016940 ∧
    upsilonUpperBlock 100000000 768 4 = 301822918 ∧
    upsilonUpperBlock 100000000 772 28 = 1860990903 ∧
    upsilonUpperBlock 100000000 800 32 = 1815657747 ∧
    upsilonUpperBlock 100000000 832 32 = 1450977929 ∧
    upsilonUpperBlock 100000000 864 32 = 1710723059 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h673 : upsilonUpperTerm 100000000 673 = 100297620 := by
      rw [upsilonUpperTerm_of_factors _ _ [673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h674 : upsilonUpperTerm 100000000 674 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h675 : upsilonUpperTerm 100000000 675 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h676 : upsilonUpperTerm 100000000 676 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h677 : upsilonUpperTerm 100000000 677 = 100295858 := by
      rw [upsilonUpperTerm_of_factors _ _ [677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h678 : upsilonUpperTerm 100000000 678 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h679 : upsilonUpperTerm 100000000 679 = 136111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h680 : upsilonUpperTerm 100000000 680 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h681 : upsilonUpperTerm 100000000 681 = 201769912 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h682 : upsilonUpperTerm 100000000 682 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h683 : upsilonUpperTerm 100000000 683 = 100293256 := by
      rw [upsilonUpperTerm_of_factors _ _ [683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h684 : upsilonUpperTerm 100000000 684 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h685 : upsilonUpperTerm 100000000 685 = 152205883 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h686 : upsilonUpperTerm 100000000 686 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h687 : upsilonUpperTerm 100000000 687 = 201754386 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h688 : upsilonUpperTerm 100000000 688 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h689 : upsilonUpperTerm 100000000 689 = 121153847 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h690 : upsilonUpperTerm 100000000 690 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h691 : upsilonUpperTerm 100000000 691 = 100289856 := by
      rw [upsilonUpperTerm_of_factors _ _ [691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h692 : upsilonUpperTerm 100000000 692 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h693 : upsilonUpperTerm 100000000 693 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h694 : upsilonUpperTerm 100000000 694 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h695 : upsilonUpperTerm 100000000 695 = 152173914 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h696 : upsilonUpperTerm 100000000 696 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h697 : upsilonUpperTerm 100000000 697 = 118125001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h698 : upsilonUpperTerm 100000000 698 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h699 : upsilonUpperTerm 100000000 699 = 201724138 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h700 : upsilonUpperTerm 100000000 700 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h701 : upsilonUpperTerm 100000000 701 = 100285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h702 : upsilonUpperTerm 100000000 702 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h703 : upsilonUpperTerm 100000000 703 = 117283951 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h704 : upsilonUpperTerm 100000000 704 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 672 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 672 1 = 100297620 := upsilonUpperBlock_step b0 h673
    have b2 : upsilonUpperBlock 100000000 672 2 = 100297620 := upsilonUpperBlock_step b1 h674
    have b3 : upsilonUpperBlock 100000000 672 3 = 100297620 := upsilonUpperBlock_step b2 h675
    have b4 : upsilonUpperBlock 100000000 672 4 = 100297620 := upsilonUpperBlock_step b3 h676
    have b5 : upsilonUpperBlock 100000000 672 5 = 200593478 := upsilonUpperBlock_step b4 h677
    have b6 : upsilonUpperBlock 100000000 672 6 = 200593478 := upsilonUpperBlock_step b5 h678
    have b7 : upsilonUpperBlock 100000000 672 7 = 336704590 := upsilonUpperBlock_step b6 h679
    have b8 : upsilonUpperBlock 100000000 672 8 = 336704590 := upsilonUpperBlock_step b7 h680
    have b9 : upsilonUpperBlock 100000000 672 9 = 538474502 := upsilonUpperBlock_step b8 h681
    have b10 : upsilonUpperBlock 100000000 672 10 = 538474502 := upsilonUpperBlock_step b9 h682
    have b11 : upsilonUpperBlock 100000000 672 11 = 638767758 := upsilonUpperBlock_step b10 h683
    have b12 : upsilonUpperBlock 100000000 672 12 = 638767758 := upsilonUpperBlock_step b11 h684
    have b13 : upsilonUpperBlock 100000000 672 13 = 790973641 := upsilonUpperBlock_step b12 h685
    have b14 : upsilonUpperBlock 100000000 672 14 = 790973641 := upsilonUpperBlock_step b13 h686
    have b15 : upsilonUpperBlock 100000000 672 15 = 992728027 := upsilonUpperBlock_step b14 h687
    have b16 : upsilonUpperBlock 100000000 672 16 = 992728027 := upsilonUpperBlock_step b15 h688
    have b17 : upsilonUpperBlock 100000000 672 17 = 1113881874 := upsilonUpperBlock_step b16 h689
    have b18 : upsilonUpperBlock 100000000 672 18 = 1113881874 := upsilonUpperBlock_step b17 h690
    have b19 : upsilonUpperBlock 100000000 672 19 = 1214171730 := upsilonUpperBlock_step b18 h691
    have b20 : upsilonUpperBlock 100000000 672 20 = 1214171730 := upsilonUpperBlock_step b19 h692
    have b21 : upsilonUpperBlock 100000000 672 21 = 1214171730 := upsilonUpperBlock_step b20 h693
    have b22 : upsilonUpperBlock 100000000 672 22 = 1214171730 := upsilonUpperBlock_step b21 h694
    have b23 : upsilonUpperBlock 100000000 672 23 = 1366345644 := upsilonUpperBlock_step b22 h695
    have b24 : upsilonUpperBlock 100000000 672 24 = 1366345644 := upsilonUpperBlock_step b23 h696
    have b25 : upsilonUpperBlock 100000000 672 25 = 1484470645 := upsilonUpperBlock_step b24 h697
    have b26 : upsilonUpperBlock 100000000 672 26 = 1484470645 := upsilonUpperBlock_step b25 h698
    have b27 : upsilonUpperBlock 100000000 672 27 = 1686194783 := upsilonUpperBlock_step b26 h699
    have b28 : upsilonUpperBlock 100000000 672 28 = 1686194783 := upsilonUpperBlock_step b27 h700
    have b29 : upsilonUpperBlock 100000000 672 29 = 1786480498 := upsilonUpperBlock_step b28 h701
    have b30 : upsilonUpperBlock 100000000 672 30 = 1786480498 := upsilonUpperBlock_step b29 h702
    have b31 : upsilonUpperBlock 100000000 672 31 = 1903764449 := upsilonUpperBlock_step b30 h703
    have b32 : upsilonUpperBlock 100000000 672 32 = 1903764449 := upsilonUpperBlock_step b31 h704
    exact b32
  ·
    have h705 : upsilonUpperTerm 100000000 705 = 313043479 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h706 : upsilonUpperTerm 100000000 706 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h707 : upsilonUpperTerm 100000000 707 = 136000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h708 : upsilonUpperTerm 100000000 708 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h709 : upsilonUpperTerm 100000000 709 = 100282486 := by
      rw [upsilonUpperTerm_of_factors _ _ [709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h710 : upsilonUpperTerm 100000000 710 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h711 : upsilonUpperTerm 100000000 711 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h712 : upsilonUpperTerm 100000000 712 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h713 : upsilonUpperTerm 100000000 713 = 116363637 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h714 : upsilonUpperTerm 100000000 714 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h715 : upsilonUpperTerm 100000000 715 = 210000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h716 : upsilonUpperTerm 100000000 716 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h717 : upsilonUpperTerm 100000000 717 = 201680673 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h718 : upsilonUpperTerm 100000000 718 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h719 : upsilonUpperTerm 100000000 719 = 100278552 := by
      rw [upsilonUpperTerm_of_factors _ _ [719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h720 : upsilonUpperTerm 100000000 720 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h721 : upsilonUpperTerm 100000000 721 = 135947713 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h722 : upsilonUpperTerm 100000000 722 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h723 : upsilonUpperTerm 100000000 723 = 201666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h724 : upsilonUpperTerm 100000000 724 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h725 : upsilonUpperTerm 100000000 725 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h726 : upsilonUpperTerm 100000000 726 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h727 : upsilonUpperTerm 100000000 727 = 100275483 := by
      rw [upsilonUpperTerm_of_factors _ _ [727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h728 : upsilonUpperTerm 100000000 728 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h729 : upsilonUpperTerm 100000000 729 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h730 : upsilonUpperTerm 100000000 730 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h731 : upsilonUpperTerm 100000000 731 = 117857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h732 : upsilonUpperTerm 100000000 732 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h733 : upsilonUpperTerm 100000000 733 = 100273225 := by
      rw [upsilonUpperTerm_of_factors _ _ [733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h734 : upsilonUpperTerm 100000000 734 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h735 : upsilonUpperTerm 100000000 735 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h736 : upsilonUpperTerm 100000000 736 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 704 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 704 1 = 313043479 := upsilonUpperBlock_step b0 h705
    have b2 : upsilonUpperBlock 100000000 704 2 = 313043479 := upsilonUpperBlock_step b1 h706
    have b3 : upsilonUpperBlock 100000000 704 3 = 449043480 := upsilonUpperBlock_step b2 h707
    have b4 : upsilonUpperBlock 100000000 704 4 = 449043480 := upsilonUpperBlock_step b3 h708
    have b5 : upsilonUpperBlock 100000000 704 5 = 549325966 := upsilonUpperBlock_step b4 h709
    have b6 : upsilonUpperBlock 100000000 704 6 = 549325966 := upsilonUpperBlock_step b5 h710
    have b7 : upsilonUpperBlock 100000000 704 7 = 549325966 := upsilonUpperBlock_step b6 h711
    have b8 : upsilonUpperBlock 100000000 704 8 = 549325966 := upsilonUpperBlock_step b7 h712
    have b9 : upsilonUpperBlock 100000000 704 9 = 665689603 := upsilonUpperBlock_step b8 h713
    have b10 : upsilonUpperBlock 100000000 704 10 = 665689603 := upsilonUpperBlock_step b9 h714
    have b11 : upsilonUpperBlock 100000000 704 11 = 875689604 := upsilonUpperBlock_step b10 h715
    have b12 : upsilonUpperBlock 100000000 704 12 = 875689604 := upsilonUpperBlock_step b11 h716
    have b13 : upsilonUpperBlock 100000000 704 13 = 1077370277 := upsilonUpperBlock_step b12 h717
    have b14 : upsilonUpperBlock 100000000 704 14 = 1077370277 := upsilonUpperBlock_step b13 h718
    have b15 : upsilonUpperBlock 100000000 704 15 = 1177648829 := upsilonUpperBlock_step b14 h719
    have b16 : upsilonUpperBlock 100000000 704 16 = 1177648829 := upsilonUpperBlock_step b15 h720
    have b17 : upsilonUpperBlock 100000000 704 17 = 1313596542 := upsilonUpperBlock_step b16 h721
    have b18 : upsilonUpperBlock 100000000 704 18 = 1313596542 := upsilonUpperBlock_step b17 h722
    have b19 : upsilonUpperBlock 100000000 704 19 = 1515263209 := upsilonUpperBlock_step b18 h723
    have b20 : upsilonUpperBlock 100000000 704 20 = 1515263209 := upsilonUpperBlock_step b19 h724
    have b21 : upsilonUpperBlock 100000000 704 21 = 1515263209 := upsilonUpperBlock_step b20 h725
    have b22 : upsilonUpperBlock 100000000 704 22 = 1515263209 := upsilonUpperBlock_step b21 h726
    have b23 : upsilonUpperBlock 100000000 704 23 = 1615538692 := upsilonUpperBlock_step b22 h727
    have b24 : upsilonUpperBlock 100000000 704 24 = 1615538692 := upsilonUpperBlock_step b23 h728
    have b25 : upsilonUpperBlock 100000000 704 25 = 1615538692 := upsilonUpperBlock_step b24 h729
    have b26 : upsilonUpperBlock 100000000 704 26 = 1615538692 := upsilonUpperBlock_step b25 h730
    have b27 : upsilonUpperBlock 100000000 704 27 = 1733395835 := upsilonUpperBlock_step b26 h731
    have b28 : upsilonUpperBlock 100000000 704 28 = 1733395835 := upsilonUpperBlock_step b27 h732
    have b29 : upsilonUpperBlock 100000000 704 29 = 1833669060 := upsilonUpperBlock_step b28 h733
    have b30 : upsilonUpperBlock 100000000 704 30 = 1833669060 := upsilonUpperBlock_step b29 h734
    have b31 : upsilonUpperBlock 100000000 704 31 = 1833669060 := upsilonUpperBlock_step b30 h735
    have b32 : upsilonUpperBlock 100000000 704 32 = 1833669060 := upsilonUpperBlock_step b31 h736
    exact b32
  ·
    have h737 : upsilonUpperTerm 100000000 737 = 123636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h738 : upsilonUpperTerm 100000000 738 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h739 : upsilonUpperTerm 100000000 739 = 100271003 := by
      rw [upsilonUpperTerm_of_factors _ _ [739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h740 : upsilonUpperTerm 100000000 740 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h741 : upsilonUpperTerm 100000000 741 = 259259260 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h742 : upsilonUpperTerm 100000000 742 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h743 : upsilonUpperTerm 100000000 743 = 100269542 := by
      rw [upsilonUpperTerm_of_factors _ _ [743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h744 : upsilonUpperTerm 100000000 744 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h745 : upsilonUpperTerm 100000000 745 = 152027028 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h746 : upsilonUpperTerm 100000000 746 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h747 : upsilonUpperTerm 100000000 747 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h748 : upsilonUpperTerm 100000000 748 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h749 : upsilonUpperTerm 100000000 749 = 135849057 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h750 : upsilonUpperTerm 100000000 750 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h751 : upsilonUpperTerm 100000000 751 = 100266667 := by
      rw [upsilonUpperTerm_of_factors _ _ [751] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h752 : upsilonUpperTerm 100000000 752 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h753 : upsilonUpperTerm 100000000 753 = 201600001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h754 : upsilonUpperTerm 100000000 754 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h755 : upsilonUpperTerm 100000000 755 = 152000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h756 : upsilonUpperTerm 100000000 756 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h757 : upsilonUpperTerm 100000000 757 = 100264551 := by
      rw [upsilonUpperTerm_of_factors _ _ [757] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h758 : upsilonUpperTerm 100000000 758 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h759 : upsilonUpperTerm 100000000 759 = 261818182 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h760 : upsilonUpperTerm 100000000 760 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h761 : upsilonUpperTerm 100000000 761 = 100263158 := by
      rw [upsilonUpperTerm_of_factors _ _ [761] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h762 : upsilonUpperTerm 100000000 762 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h763 : upsilonUpperTerm 100000000 763 = 135802470 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h764 : upsilonUpperTerm 100000000 764 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h765 : upsilonUpperTerm 100000000 765 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h766 : upsilonUpperTerm 100000000 766 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h767 : upsilonUpperTerm 100000000 767 = 120689656 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h768 : upsilonUpperTerm 100000000 768 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 736 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 736 1 = 123636364 := upsilonUpperBlock_step b0 h737
    have b2 : upsilonUpperBlock 100000000 736 2 = 123636364 := upsilonUpperBlock_step b1 h738
    have b3 : upsilonUpperBlock 100000000 736 3 = 223907367 := upsilonUpperBlock_step b2 h739
    have b4 : upsilonUpperBlock 100000000 736 4 = 223907367 := upsilonUpperBlock_step b3 h740
    have b5 : upsilonUpperBlock 100000000 736 5 = 483166627 := upsilonUpperBlock_step b4 h741
    have b6 : upsilonUpperBlock 100000000 736 6 = 483166627 := upsilonUpperBlock_step b5 h742
    have b7 : upsilonUpperBlock 100000000 736 7 = 583436169 := upsilonUpperBlock_step b6 h743
    have b8 : upsilonUpperBlock 100000000 736 8 = 583436169 := upsilonUpperBlock_step b7 h744
    have b9 : upsilonUpperBlock 100000000 736 9 = 735463197 := upsilonUpperBlock_step b8 h745
    have b10 : upsilonUpperBlock 100000000 736 10 = 735463197 := upsilonUpperBlock_step b9 h746
    have b11 : upsilonUpperBlock 100000000 736 11 = 735463197 := upsilonUpperBlock_step b10 h747
    have b12 : upsilonUpperBlock 100000000 736 12 = 735463197 := upsilonUpperBlock_step b11 h748
    have b13 : upsilonUpperBlock 100000000 736 13 = 871312254 := upsilonUpperBlock_step b12 h749
    have b14 : upsilonUpperBlock 100000000 736 14 = 871312254 := upsilonUpperBlock_step b13 h750
    have b15 : upsilonUpperBlock 100000000 736 15 = 971578921 := upsilonUpperBlock_step b14 h751
    have b16 : upsilonUpperBlock 100000000 736 16 = 971578921 := upsilonUpperBlock_step b15 h752
    have b17 : upsilonUpperBlock 100000000 736 17 = 1173178922 := upsilonUpperBlock_step b16 h753
    have b18 : upsilonUpperBlock 100000000 736 18 = 1173178922 := upsilonUpperBlock_step b17 h754
    have b19 : upsilonUpperBlock 100000000 736 19 = 1325178923 := upsilonUpperBlock_step b18 h755
    have b20 : upsilonUpperBlock 100000000 736 20 = 1325178923 := upsilonUpperBlock_step b19 h756
    have b21 : upsilonUpperBlock 100000000 736 21 = 1425443474 := upsilonUpperBlock_step b20 h757
    have b22 : upsilonUpperBlock 100000000 736 22 = 1425443474 := upsilonUpperBlock_step b21 h758
    have b23 : upsilonUpperBlock 100000000 736 23 = 1687261656 := upsilonUpperBlock_step b22 h759
    have b24 : upsilonUpperBlock 100000000 736 24 = 1687261656 := upsilonUpperBlock_step b23 h760
    have b25 : upsilonUpperBlock 100000000 736 25 = 1787524814 := upsilonUpperBlock_step b24 h761
    have b26 : upsilonUpperBlock 100000000 736 26 = 1787524814 := upsilonUpperBlock_step b25 h762
    have b27 : upsilonUpperBlock 100000000 736 27 = 1923327284 := upsilonUpperBlock_step b26 h763
    have b28 : upsilonUpperBlock 100000000 736 28 = 1923327284 := upsilonUpperBlock_step b27 h764
    have b29 : upsilonUpperBlock 100000000 736 29 = 1923327284 := upsilonUpperBlock_step b28 h765
    have b30 : upsilonUpperBlock 100000000 736 30 = 1923327284 := upsilonUpperBlock_step b29 h766
    have b31 : upsilonUpperBlock 100000000 736 31 = 2044016940 := upsilonUpperBlock_step b30 h767
    have b32 : upsilonUpperBlock 100000000 736 32 = 2044016940 := upsilonUpperBlock_step b31 h768
    exact b32
  ·
    have h769 : upsilonUpperTerm 100000000 769 = 100260417 := by
      rw [upsilonUpperTerm_of_factors _ _ [769] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h770 : upsilonUpperTerm 100000000 770 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h771 : upsilonUpperTerm 100000000 771 = 201562501 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h772 : upsilonUpperTerm 100000000 772 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 768 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 768 1 = 100260417 := upsilonUpperBlock_step b0 h769
    have b2 : upsilonUpperBlock 100000000 768 2 = 100260417 := upsilonUpperBlock_step b1 h770
    have b3 : upsilonUpperBlock 100000000 768 3 = 301822918 := upsilonUpperBlock_step b2 h771
    have b4 : upsilonUpperBlock 100000000 768 4 = 301822918 := upsilonUpperBlock_step b3 h772
    exact b4
  ·
    have h773 : upsilonUpperTerm 100000000 773 = 100259068 := by
      rw [upsilonUpperTerm_of_factors _ _ [773] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h774 : upsilonUpperTerm 100000000 774 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h775 : upsilonUpperTerm 100000000 775 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h776 : upsilonUpperTerm 100000000 776 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h777 : upsilonUpperTerm 100000000 777 = 281481482 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h778 : upsilonUpperTerm 100000000 778 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h779 : upsilonUpperTerm 100000000 779 = 116666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h780 : upsilonUpperTerm 100000000 780 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h781 : upsilonUpperTerm 100000000 781 = 123428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h782 : upsilonUpperTerm 100000000 782 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h783 : upsilonUpperTerm 100000000 783 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h784 : upsilonUpperTerm 100000000 784 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h785 : upsilonUpperTerm 100000000 785 = 151923077 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h786 : upsilonUpperTerm 100000000 786 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h787 : upsilonUpperTerm 100000000 787 = 100254453 := by
      rw [upsilonUpperTerm_of_factors _ _ [787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h788 : upsilonUpperTerm 100000000 788 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h789 : upsilonUpperTerm 100000000 789 = 201526718 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h790 : upsilonUpperTerm 100000000 790 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h791 : upsilonUpperTerm 100000000 791 = 135714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h792 : upsilonUpperTerm 100000000 792 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h793 : upsilonUpperTerm 100000000 793 = 120555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h794 : upsilonUpperTerm 100000000 794 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h795 : upsilonUpperTerm 100000000 795 = 311538462 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h796 : upsilonUpperTerm 100000000 796 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h797 : upsilonUpperTerm 100000000 797 = 100251257 := by
      rw [upsilonUpperTerm_of_factors _ _ [797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h798 : upsilonUpperTerm 100000000 798 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h799 : upsilonUpperTerm 100000000 799 = 117391305 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h800 : upsilonUpperTerm 100000000 800 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 772 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 772 1 = 100259068 := upsilonUpperBlock_step b0 h773
    have b2 : upsilonUpperBlock 100000000 772 2 = 100259068 := upsilonUpperBlock_step b1 h774
    have b3 : upsilonUpperBlock 100000000 772 3 = 100259068 := upsilonUpperBlock_step b2 h775
    have b4 : upsilonUpperBlock 100000000 772 4 = 100259068 := upsilonUpperBlock_step b3 h776
    have b5 : upsilonUpperBlock 100000000 772 5 = 381740550 := upsilonUpperBlock_step b4 h777
    have b6 : upsilonUpperBlock 100000000 772 6 = 381740550 := upsilonUpperBlock_step b5 h778
    have b7 : upsilonUpperBlock 100000000 772 7 = 498407217 := upsilonUpperBlock_step b6 h779
    have b8 : upsilonUpperBlock 100000000 772 8 = 498407217 := upsilonUpperBlock_step b7 h780
    have b9 : upsilonUpperBlock 100000000 772 9 = 621835789 := upsilonUpperBlock_step b8 h781
    have b10 : upsilonUpperBlock 100000000 772 10 = 621835789 := upsilonUpperBlock_step b9 h782
    have b11 : upsilonUpperBlock 100000000 772 11 = 621835789 := upsilonUpperBlock_step b10 h783
    have b12 : upsilonUpperBlock 100000000 772 12 = 621835789 := upsilonUpperBlock_step b11 h784
    have b13 : upsilonUpperBlock 100000000 772 13 = 773758866 := upsilonUpperBlock_step b12 h785
    have b14 : upsilonUpperBlock 100000000 772 14 = 773758866 := upsilonUpperBlock_step b13 h786
    have b15 : upsilonUpperBlock 100000000 772 15 = 874013319 := upsilonUpperBlock_step b14 h787
    have b16 : upsilonUpperBlock 100000000 772 16 = 874013319 := upsilonUpperBlock_step b15 h788
    have b17 : upsilonUpperBlock 100000000 772 17 = 1075540037 := upsilonUpperBlock_step b16 h789
    have b18 : upsilonUpperBlock 100000000 772 18 = 1075540037 := upsilonUpperBlock_step b17 h790
    have b19 : upsilonUpperBlock 100000000 772 19 = 1211254323 := upsilonUpperBlock_step b18 h791
    have b20 : upsilonUpperBlock 100000000 772 20 = 1211254323 := upsilonUpperBlock_step b19 h792
    have b21 : upsilonUpperBlock 100000000 772 21 = 1331809879 := upsilonUpperBlock_step b20 h793
    have b22 : upsilonUpperBlock 100000000 772 22 = 1331809879 := upsilonUpperBlock_step b21 h794
    have b23 : upsilonUpperBlock 100000000 772 23 = 1643348341 := upsilonUpperBlock_step b22 h795
    have b24 : upsilonUpperBlock 100000000 772 24 = 1643348341 := upsilonUpperBlock_step b23 h796
    have b25 : upsilonUpperBlock 100000000 772 25 = 1743599598 := upsilonUpperBlock_step b24 h797
    have b26 : upsilonUpperBlock 100000000 772 26 = 1743599598 := upsilonUpperBlock_step b25 h798
    have b27 : upsilonUpperBlock 100000000 772 27 = 1860990903 := upsilonUpperBlock_step b26 h799
    have b28 : upsilonUpperBlock 100000000 772 28 = 1860990903 := upsilonUpperBlock_step b27 h800
    exact b28
  ·
    have h801 : upsilonUpperTerm 100000000 801 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h802 : upsilonUpperTerm 100000000 802 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h803 : upsilonUpperTerm 100000000 803 = 123333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h804 : upsilonUpperTerm 100000000 804 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h805 : upsilonUpperTerm 100000000 805 = 218181819 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h806 : upsilonUpperTerm 100000000 806 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h807 : upsilonUpperTerm 100000000 807 = 201492538 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h808 : upsilonUpperTerm 100000000 808 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h809 : upsilonUpperTerm 100000000 809 = 100247525 := by
      rw [upsilonUpperTerm_of_factors _ _ [809] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h810 : upsilonUpperTerm 100000000 810 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h811 : upsilonUpperTerm 100000000 811 = 100246914 := by
      rw [upsilonUpperTerm_of_factors _ _ [811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h812 : upsilonUpperTerm 100000000 812 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h813 : upsilonUpperTerm 100000000 813 = 201481482 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h814 : upsilonUpperTerm 100000000 814 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h815 : upsilonUpperTerm 100000000 815 = 151851852 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h816 : upsilonUpperTerm 100000000 816 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h817 : upsilonUpperTerm 100000000 817 = 116402117 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h818 : upsilonUpperTerm 100000000 818 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h819 : upsilonUpperTerm 100000000 819 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h820 : upsilonUpperTerm 100000000 820 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h821 : upsilonUpperTerm 100000000 821 = 100243903 := by
      rw [upsilonUpperTerm_of_factors _ _ [821] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h822 : upsilonUpperTerm 100000000 822 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h823 : upsilonUpperTerm 100000000 823 = 100243310 := by
      rw [upsilonUpperTerm_of_factors _ _ [823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h824 : upsilonUpperTerm 100000000 824 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h825 : upsilonUpperTerm 100000000 825 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h826 : upsilonUpperTerm 100000000 826 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h827 : upsilonUpperTerm 100000000 827 = 100242131 := by
      rw [upsilonUpperTerm_of_factors _ _ [827] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h828 : upsilonUpperTerm 100000000 828 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h829 : upsilonUpperTerm 100000000 829 = 100241546 := by
      rw [upsilonUpperTerm_of_factors _ _ [829] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h830 : upsilonUpperTerm 100000000 830 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h831 : upsilonUpperTerm 100000000 831 = 201449276 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h832 : upsilonUpperTerm 100000000 832 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 800 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 800 1 = 0 := upsilonUpperBlock_step b0 h801
    have b2 : upsilonUpperBlock 100000000 800 2 = 0 := upsilonUpperBlock_step b1 h802
    have b3 : upsilonUpperBlock 100000000 800 3 = 123333334 := upsilonUpperBlock_step b2 h803
    have b4 : upsilonUpperBlock 100000000 800 4 = 123333334 := upsilonUpperBlock_step b3 h804
    have b5 : upsilonUpperBlock 100000000 800 5 = 341515153 := upsilonUpperBlock_step b4 h805
    have b6 : upsilonUpperBlock 100000000 800 6 = 341515153 := upsilonUpperBlock_step b5 h806
    have b7 : upsilonUpperBlock 100000000 800 7 = 543007691 := upsilonUpperBlock_step b6 h807
    have b8 : upsilonUpperBlock 100000000 800 8 = 543007691 := upsilonUpperBlock_step b7 h808
    have b9 : upsilonUpperBlock 100000000 800 9 = 643255216 := upsilonUpperBlock_step b8 h809
    have b10 : upsilonUpperBlock 100000000 800 10 = 643255216 := upsilonUpperBlock_step b9 h810
    have b11 : upsilonUpperBlock 100000000 800 11 = 743502130 := upsilonUpperBlock_step b10 h811
    have b12 : upsilonUpperBlock 100000000 800 12 = 743502130 := upsilonUpperBlock_step b11 h812
    have b13 : upsilonUpperBlock 100000000 800 13 = 944983612 := upsilonUpperBlock_step b12 h813
    have b14 : upsilonUpperBlock 100000000 800 14 = 944983612 := upsilonUpperBlock_step b13 h814
    have b15 : upsilonUpperBlock 100000000 800 15 = 1096835464 := upsilonUpperBlock_step b14 h815
    have b16 : upsilonUpperBlock 100000000 800 16 = 1096835464 := upsilonUpperBlock_step b15 h816
    have b17 : upsilonUpperBlock 100000000 800 17 = 1213237581 := upsilonUpperBlock_step b16 h817
    have b18 : upsilonUpperBlock 100000000 800 18 = 1213237581 := upsilonUpperBlock_step b17 h818
    have b19 : upsilonUpperBlock 100000000 800 19 = 1213237581 := upsilonUpperBlock_step b18 h819
    have b20 : upsilonUpperBlock 100000000 800 20 = 1213237581 := upsilonUpperBlock_step b19 h820
    have b21 : upsilonUpperBlock 100000000 800 21 = 1313481484 := upsilonUpperBlock_step b20 h821
    have b22 : upsilonUpperBlock 100000000 800 22 = 1313481484 := upsilonUpperBlock_step b21 h822
    have b23 : upsilonUpperBlock 100000000 800 23 = 1413724794 := upsilonUpperBlock_step b22 h823
    have b24 : upsilonUpperBlock 100000000 800 24 = 1413724794 := upsilonUpperBlock_step b23 h824
    have b25 : upsilonUpperBlock 100000000 800 25 = 1413724794 := upsilonUpperBlock_step b24 h825
    have b26 : upsilonUpperBlock 100000000 800 26 = 1413724794 := upsilonUpperBlock_step b25 h826
    have b27 : upsilonUpperBlock 100000000 800 27 = 1513966925 := upsilonUpperBlock_step b26 h827
    have b28 : upsilonUpperBlock 100000000 800 28 = 1513966925 := upsilonUpperBlock_step b27 h828
    have b29 : upsilonUpperBlock 100000000 800 29 = 1614208471 := upsilonUpperBlock_step b28 h829
    have b30 : upsilonUpperBlock 100000000 800 30 = 1614208471 := upsilonUpperBlock_step b29 h830
    have b31 : upsilonUpperBlock 100000000 800 31 = 1815657747 := upsilonUpperBlock_step b30 h831
    have b32 : upsilonUpperBlock 100000000 800 32 = 1815657747 := upsilonUpperBlock_step b31 h832
    exact b32
  ·
    have h833 : upsilonUpperTerm 100000000 833 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h834 : upsilonUpperTerm 100000000 834 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h835 : upsilonUpperTerm 100000000 835 = 151807229 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h836 : upsilonUpperTerm 100000000 836 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h837 : upsilonUpperTerm 100000000 837 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h838 : upsilonUpperTerm 100000000 838 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h839 : upsilonUpperTerm 100000000 839 = 100238664 := by
      rw [upsilonUpperTerm_of_factors _ _ [839] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h840 : upsilonUpperTerm 100000000 840 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h841 : upsilonUpperTerm 100000000 841 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h842 : upsilonUpperTerm 100000000 842 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h843 : upsilonUpperTerm 100000000 843 = 201428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h844 : upsilonUpperTerm 100000000 844 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h845 : upsilonUpperTerm 100000000 845 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h846 : upsilonUpperTerm 100000000 846 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h847 : upsilonUpperTerm 100000000 847 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h848 : upsilonUpperTerm 100000000 848 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h849 : upsilonUpperTerm 100000000 849 = 201418440 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h850 : upsilonUpperTerm 100000000 850 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h851 : upsilonUpperTerm 100000000 851 = 115151516 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h852 : upsilonUpperTerm 100000000 852 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h853 : upsilonUpperTerm 100000000 853 = 100234742 := by
      rw [upsilonUpperTerm_of_factors _ _ [853] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h854 : upsilonUpperTerm 100000000 854 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h855 : upsilonUpperTerm 100000000 855 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h856 : upsilonUpperTerm 100000000 856 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h857 : upsilonUpperTerm 100000000 857 = 100233645 := by
      rw [upsilonUpperTerm_of_factors _ _ [857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h858 : upsilonUpperTerm 100000000 858 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h859 : upsilonUpperTerm 100000000 859 = 100233101 := by
      rw [upsilonUpperTerm_of_factors _ _ [859] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h860 : upsilonUpperTerm 100000000 860 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h861 : upsilonUpperTerm 100000000 861 = 280000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h862 : upsilonUpperTerm 100000000 862 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h863 : upsilonUpperTerm 100000000 863 = 100232019 := by
      rw [upsilonUpperTerm_of_factors _ _ [863] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h864 : upsilonUpperTerm 100000000 864 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 832 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 832 1 = 0 := upsilonUpperBlock_step b0 h833
    have b2 : upsilonUpperBlock 100000000 832 2 = 0 := upsilonUpperBlock_step b1 h834
    have b3 : upsilonUpperBlock 100000000 832 3 = 151807229 := upsilonUpperBlock_step b2 h835
    have b4 : upsilonUpperBlock 100000000 832 4 = 151807229 := upsilonUpperBlock_step b3 h836
    have b5 : upsilonUpperBlock 100000000 832 5 = 151807229 := upsilonUpperBlock_step b4 h837
    have b6 : upsilonUpperBlock 100000000 832 6 = 151807229 := upsilonUpperBlock_step b5 h838
    have b7 : upsilonUpperBlock 100000000 832 7 = 252045893 := upsilonUpperBlock_step b6 h839
    have b8 : upsilonUpperBlock 100000000 832 8 = 252045893 := upsilonUpperBlock_step b7 h840
    have b9 : upsilonUpperBlock 100000000 832 9 = 252045893 := upsilonUpperBlock_step b8 h841
    have b10 : upsilonUpperBlock 100000000 832 10 = 252045893 := upsilonUpperBlock_step b9 h842
    have b11 : upsilonUpperBlock 100000000 832 11 = 453474465 := upsilonUpperBlock_step b10 h843
    have b12 : upsilonUpperBlock 100000000 832 12 = 453474465 := upsilonUpperBlock_step b11 h844
    have b13 : upsilonUpperBlock 100000000 832 13 = 453474465 := upsilonUpperBlock_step b12 h845
    have b14 : upsilonUpperBlock 100000000 832 14 = 453474465 := upsilonUpperBlock_step b13 h846
    have b15 : upsilonUpperBlock 100000000 832 15 = 453474465 := upsilonUpperBlock_step b14 h847
    have b16 : upsilonUpperBlock 100000000 832 16 = 453474465 := upsilonUpperBlock_step b15 h848
    have b17 : upsilonUpperBlock 100000000 832 17 = 654892905 := upsilonUpperBlock_step b16 h849
    have b18 : upsilonUpperBlock 100000000 832 18 = 654892905 := upsilonUpperBlock_step b17 h850
    have b19 : upsilonUpperBlock 100000000 832 19 = 770044421 := upsilonUpperBlock_step b18 h851
    have b20 : upsilonUpperBlock 100000000 832 20 = 770044421 := upsilonUpperBlock_step b19 h852
    have b21 : upsilonUpperBlock 100000000 832 21 = 870279163 := upsilonUpperBlock_step b20 h853
    have b22 : upsilonUpperBlock 100000000 832 22 = 870279163 := upsilonUpperBlock_step b21 h854
    have b23 : upsilonUpperBlock 100000000 832 23 = 870279163 := upsilonUpperBlock_step b22 h855
    have b24 : upsilonUpperBlock 100000000 832 24 = 870279163 := upsilonUpperBlock_step b23 h856
    have b25 : upsilonUpperBlock 100000000 832 25 = 970512808 := upsilonUpperBlock_step b24 h857
    have b26 : upsilonUpperBlock 100000000 832 26 = 970512808 := upsilonUpperBlock_step b25 h858
    have b27 : upsilonUpperBlock 100000000 832 27 = 1070745909 := upsilonUpperBlock_step b26 h859
    have b28 : upsilonUpperBlock 100000000 832 28 = 1070745909 := upsilonUpperBlock_step b27 h860
    have b29 : upsilonUpperBlock 100000000 832 29 = 1350745910 := upsilonUpperBlock_step b28 h861
    have b30 : upsilonUpperBlock 100000000 832 30 = 1350745910 := upsilonUpperBlock_step b29 h862
    have b31 : upsilonUpperBlock 100000000 832 31 = 1450977929 := upsilonUpperBlock_step b30 h863
    have b32 : upsilonUpperBlock 100000000 832 32 = 1450977929 := upsilonUpperBlock_step b31 h864
    exact b32
  ·
    have h865 : upsilonUpperTerm 100000000 865 = 151744187 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h866 : upsilonUpperTerm 100000000 866 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h867 : upsilonUpperTerm 100000000 867 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h868 : upsilonUpperTerm 100000000 868 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h869 : upsilonUpperTerm 100000000 869 = 123076924 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h870 : upsilonUpperTerm 100000000 870 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h871 : upsilonUpperTerm 100000000 871 = 120202021 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h872 : upsilonUpperTerm 100000000 872 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h873 : upsilonUpperTerm 100000000 873 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h874 : upsilonUpperTerm 100000000 874 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h875 : upsilonUpperTerm 100000000 875 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h876 : upsilonUpperTerm 100000000 876 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h877 : upsilonUpperTerm 100000000 877 = 100228311 := by
      rw [upsilonUpperTerm_of_factors _ _ [877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h878 : upsilonUpperTerm 100000000 878 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h879 : upsilonUpperTerm 100000000 879 = 201369864 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h880 : upsilonUpperTerm 100000000 880 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h881 : upsilonUpperTerm 100000000 881 = 100227273 := by
      rw [upsilonUpperTerm_of_factors _ _ [881] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h882 : upsilonUpperTerm 100000000 882 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h883 : upsilonUpperTerm 100000000 883 = 100226758 := by
      rw [upsilonUpperTerm_of_factors _ _ [883] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h884 : upsilonUpperTerm 100000000 884 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h885 : upsilonUpperTerm 100000000 885 = 310344828 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h886 : upsilonUpperTerm 100000000 886 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h887 : upsilonUpperTerm 100000000 887 = 100225734 := by
      rw [upsilonUpperTerm_of_factors _ _ [887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h888 : upsilonUpperTerm 100000000 888 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h889 : upsilonUpperTerm 100000000 889 = 135449736 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h890 : upsilonUpperTerm 100000000 890 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h891 : upsilonUpperTerm 100000000 891 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h892 : upsilonUpperTerm 100000000 892 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h893 : upsilonUpperTerm 100000000 893 = 115942029 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h894 : upsilonUpperTerm 100000000 894 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h895 : upsilonUpperTerm 100000000 895 = 151685394 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h896 : upsilonUpperTerm 100000000 896 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 864 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 864 1 = 151744187 := upsilonUpperBlock_step b0 h865
    have b2 : upsilonUpperBlock 100000000 864 2 = 151744187 := upsilonUpperBlock_step b1 h866
    have b3 : upsilonUpperBlock 100000000 864 3 = 151744187 := upsilonUpperBlock_step b2 h867
    have b4 : upsilonUpperBlock 100000000 864 4 = 151744187 := upsilonUpperBlock_step b3 h868
    have b5 : upsilonUpperBlock 100000000 864 5 = 274821111 := upsilonUpperBlock_step b4 h869
    have b6 : upsilonUpperBlock 100000000 864 6 = 274821111 := upsilonUpperBlock_step b5 h870
    have b7 : upsilonUpperBlock 100000000 864 7 = 395023132 := upsilonUpperBlock_step b6 h871
    have b8 : upsilonUpperBlock 100000000 864 8 = 395023132 := upsilonUpperBlock_step b7 h872
    have b9 : upsilonUpperBlock 100000000 864 9 = 395023132 := upsilonUpperBlock_step b8 h873
    have b10 : upsilonUpperBlock 100000000 864 10 = 395023132 := upsilonUpperBlock_step b9 h874
    have b11 : upsilonUpperBlock 100000000 864 11 = 395023132 := upsilonUpperBlock_step b10 h875
    have b12 : upsilonUpperBlock 100000000 864 12 = 395023132 := upsilonUpperBlock_step b11 h876
    have b13 : upsilonUpperBlock 100000000 864 13 = 495251443 := upsilonUpperBlock_step b12 h877
    have b14 : upsilonUpperBlock 100000000 864 14 = 495251443 := upsilonUpperBlock_step b13 h878
    have b15 : upsilonUpperBlock 100000000 864 15 = 696621307 := upsilonUpperBlock_step b14 h879
    have b16 : upsilonUpperBlock 100000000 864 16 = 696621307 := upsilonUpperBlock_step b15 h880
    have b17 : upsilonUpperBlock 100000000 864 17 = 796848580 := upsilonUpperBlock_step b16 h881
    have b18 : upsilonUpperBlock 100000000 864 18 = 796848580 := upsilonUpperBlock_step b17 h882
    have b19 : upsilonUpperBlock 100000000 864 19 = 897075338 := upsilonUpperBlock_step b18 h883
    have b20 : upsilonUpperBlock 100000000 864 20 = 897075338 := upsilonUpperBlock_step b19 h884
    have b21 : upsilonUpperBlock 100000000 864 21 = 1207420166 := upsilonUpperBlock_step b20 h885
    have b22 : upsilonUpperBlock 100000000 864 22 = 1207420166 := upsilonUpperBlock_step b21 h886
    have b23 : upsilonUpperBlock 100000000 864 23 = 1307645900 := upsilonUpperBlock_step b22 h887
    have b24 : upsilonUpperBlock 100000000 864 24 = 1307645900 := upsilonUpperBlock_step b23 h888
    have b25 : upsilonUpperBlock 100000000 864 25 = 1443095636 := upsilonUpperBlock_step b24 h889
    have b26 : upsilonUpperBlock 100000000 864 26 = 1443095636 := upsilonUpperBlock_step b25 h890
    have b27 : upsilonUpperBlock 100000000 864 27 = 1443095636 := upsilonUpperBlock_step b26 h891
    have b28 : upsilonUpperBlock 100000000 864 28 = 1443095636 := upsilonUpperBlock_step b27 h892
    have b29 : upsilonUpperBlock 100000000 864 29 = 1559037665 := upsilonUpperBlock_step b28 h893
    have b30 : upsilonUpperBlock 100000000 864 30 = 1559037665 := upsilonUpperBlock_step b29 h894
    have b31 : upsilonUpperBlock 100000000 864 31 = 1710723059 := upsilonUpperBlock_step b30 h895
    have b32 : upsilonUpperBlock 100000000 864 32 = 1710723059 := upsilonUpperBlock_step b31 h896
    exact b32

end Subcubic.UpsilonFinite
