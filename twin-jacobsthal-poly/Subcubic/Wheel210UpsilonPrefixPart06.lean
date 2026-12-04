import Subcubic.Wheel210UpsilonPrefixPart04

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_06 :
    wheelUpsilonUpperBlock 100000000 672 32 = 858025104 ∧
    wheelUpsilonUpperBlock 100000000 704 32 = 635330526 ∧
    wheelUpsilonUpperBlock 100000000 736 32 = 745660941 ∧
    wheelUpsilonUpperBlock 100000000 768 32 = 879067295 ∧
    wheelUpsilonUpperBlock 100000000 800 28 = 740959234 ∧
    wheelUpsilonUpperBlock 100000000 828 4 = 100241546 ∧
    wheelUpsilonUpperBlock 100000000 832 32 = 616323687 ∧
    wheelUpsilonUpperBlock 100000000 864 32 = 760129050 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h673 : wheelUpsilonUpperTerm 100000000 673 = 100297620 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h674 : wheelUpsilonUpperTerm 100000000 674 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h675 : wheelUpsilonUpperTerm 100000000 675 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h676 : wheelUpsilonUpperTerm 100000000 676 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h677 : wheelUpsilonUpperTerm 100000000 677 = 100295858 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h678 : wheelUpsilonUpperTerm 100000000 678 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h679 : wheelUpsilonUpperTerm 100000000 679 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h680 : wheelUpsilonUpperTerm 100000000 680 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h681 : wheelUpsilonUpperTerm 100000000 681 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h682 : wheelUpsilonUpperTerm 100000000 682 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h683 : wheelUpsilonUpperTerm 100000000 683 = 100293256 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h684 : wheelUpsilonUpperTerm 100000000 684 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h685 : wheelUpsilonUpperTerm 100000000 685 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h686 : wheelUpsilonUpperTerm 100000000 686 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h687 : wheelUpsilonUpperTerm 100000000 687 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h688 : wheelUpsilonUpperTerm 100000000 688 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h689 : wheelUpsilonUpperTerm 100000000 689 = 121153847 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h690 : wheelUpsilonUpperTerm 100000000 690 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h691 : wheelUpsilonUpperTerm 100000000 691 = 100289856 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h692 : wheelUpsilonUpperTerm 100000000 692 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h693 : wheelUpsilonUpperTerm 100000000 693 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h694 : wheelUpsilonUpperTerm 100000000 694 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h695 : wheelUpsilonUpperTerm 100000000 695 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h696 : wheelUpsilonUpperTerm 100000000 696 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h697 : wheelUpsilonUpperTerm 100000000 697 = 118125001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h698 : wheelUpsilonUpperTerm 100000000 698 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h699 : wheelUpsilonUpperTerm 100000000 699 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h700 : wheelUpsilonUpperTerm 100000000 700 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h701 : wheelUpsilonUpperTerm 100000000 701 = 100285715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h702 : wheelUpsilonUpperTerm 100000000 702 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h703 : wheelUpsilonUpperTerm 100000000 703 = 117283951 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h704 : wheelUpsilonUpperTerm 100000000 704 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 672 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 672 1 = 100297620 := wheelUpsilonUpperBlock_step b0 h673
    have b2 : wheelUpsilonUpperBlock 100000000 672 2 = 100297620 := wheelUpsilonUpperBlock_step b1 h674
    have b3 : wheelUpsilonUpperBlock 100000000 672 3 = 100297620 := wheelUpsilonUpperBlock_step b2 h675
    have b4 : wheelUpsilonUpperBlock 100000000 672 4 = 100297620 := wheelUpsilonUpperBlock_step b3 h676
    have b5 : wheelUpsilonUpperBlock 100000000 672 5 = 200593478 := wheelUpsilonUpperBlock_step b4 h677
    have b6 : wheelUpsilonUpperBlock 100000000 672 6 = 200593478 := wheelUpsilonUpperBlock_step b5 h678
    have b7 : wheelUpsilonUpperBlock 100000000 672 7 = 200593478 := wheelUpsilonUpperBlock_step b6 h679
    have b8 : wheelUpsilonUpperBlock 100000000 672 8 = 200593478 := wheelUpsilonUpperBlock_step b7 h680
    have b9 : wheelUpsilonUpperBlock 100000000 672 9 = 200593478 := wheelUpsilonUpperBlock_step b8 h681
    have b10 : wheelUpsilonUpperBlock 100000000 672 10 = 200593478 := wheelUpsilonUpperBlock_step b9 h682
    have b11 : wheelUpsilonUpperBlock 100000000 672 11 = 300886734 := wheelUpsilonUpperBlock_step b10 h683
    have b12 : wheelUpsilonUpperBlock 100000000 672 12 = 300886734 := wheelUpsilonUpperBlock_step b11 h684
    have b13 : wheelUpsilonUpperBlock 100000000 672 13 = 300886734 := wheelUpsilonUpperBlock_step b12 h685
    have b14 : wheelUpsilonUpperBlock 100000000 672 14 = 300886734 := wheelUpsilonUpperBlock_step b13 h686
    have b15 : wheelUpsilonUpperBlock 100000000 672 15 = 300886734 := wheelUpsilonUpperBlock_step b14 h687
    have b16 : wheelUpsilonUpperBlock 100000000 672 16 = 300886734 := wheelUpsilonUpperBlock_step b15 h688
    have b17 : wheelUpsilonUpperBlock 100000000 672 17 = 422040581 := wheelUpsilonUpperBlock_step b16 h689
    have b18 : wheelUpsilonUpperBlock 100000000 672 18 = 422040581 := wheelUpsilonUpperBlock_step b17 h690
    have b19 : wheelUpsilonUpperBlock 100000000 672 19 = 522330437 := wheelUpsilonUpperBlock_step b18 h691
    have b20 : wheelUpsilonUpperBlock 100000000 672 20 = 522330437 := wheelUpsilonUpperBlock_step b19 h692
    have b21 : wheelUpsilonUpperBlock 100000000 672 21 = 522330437 := wheelUpsilonUpperBlock_step b20 h693
    have b22 : wheelUpsilonUpperBlock 100000000 672 22 = 522330437 := wheelUpsilonUpperBlock_step b21 h694
    have b23 : wheelUpsilonUpperBlock 100000000 672 23 = 522330437 := wheelUpsilonUpperBlock_step b22 h695
    have b24 : wheelUpsilonUpperBlock 100000000 672 24 = 522330437 := wheelUpsilonUpperBlock_step b23 h696
    have b25 : wheelUpsilonUpperBlock 100000000 672 25 = 640455438 := wheelUpsilonUpperBlock_step b24 h697
    have b26 : wheelUpsilonUpperBlock 100000000 672 26 = 640455438 := wheelUpsilonUpperBlock_step b25 h698
    have b27 : wheelUpsilonUpperBlock 100000000 672 27 = 640455438 := wheelUpsilonUpperBlock_step b26 h699
    have b28 : wheelUpsilonUpperBlock 100000000 672 28 = 640455438 := wheelUpsilonUpperBlock_step b27 h700
    have b29 : wheelUpsilonUpperBlock 100000000 672 29 = 740741153 := wheelUpsilonUpperBlock_step b28 h701
    have b30 : wheelUpsilonUpperBlock 100000000 672 30 = 740741153 := wheelUpsilonUpperBlock_step b29 h702
    have b31 : wheelUpsilonUpperBlock 100000000 672 31 = 858025104 := wheelUpsilonUpperBlock_step b30 h703
    have b32 : wheelUpsilonUpperBlock 100000000 672 32 = 858025104 := wheelUpsilonUpperBlock_step b31 h704
    exact b32
  ·
    have h705 : wheelUpsilonUpperTerm 100000000 705 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h706 : wheelUpsilonUpperTerm 100000000 706 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h707 : wheelUpsilonUpperTerm 100000000 707 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h708 : wheelUpsilonUpperTerm 100000000 708 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h709 : wheelUpsilonUpperTerm 100000000 709 = 100282486 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h710 : wheelUpsilonUpperTerm 100000000 710 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h711 : wheelUpsilonUpperTerm 100000000 711 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h712 : wheelUpsilonUpperTerm 100000000 712 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h713 : wheelUpsilonUpperTerm 100000000 713 = 116363637 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h714 : wheelUpsilonUpperTerm 100000000 714 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h715 : wheelUpsilonUpperTerm 100000000 715 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h716 : wheelUpsilonUpperTerm 100000000 716 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h717 : wheelUpsilonUpperTerm 100000000 717 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h718 : wheelUpsilonUpperTerm 100000000 718 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h719 : wheelUpsilonUpperTerm 100000000 719 = 100278552 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h720 : wheelUpsilonUpperTerm 100000000 720 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h721 : wheelUpsilonUpperTerm 100000000 721 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h722 : wheelUpsilonUpperTerm 100000000 722 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h723 : wheelUpsilonUpperTerm 100000000 723 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h724 : wheelUpsilonUpperTerm 100000000 724 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h725 : wheelUpsilonUpperTerm 100000000 725 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h726 : wheelUpsilonUpperTerm 100000000 726 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h727 : wheelUpsilonUpperTerm 100000000 727 = 100275483 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h728 : wheelUpsilonUpperTerm 100000000 728 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h729 : wheelUpsilonUpperTerm 100000000 729 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h730 : wheelUpsilonUpperTerm 100000000 730 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h731 : wheelUpsilonUpperTerm 100000000 731 = 117857143 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h732 : wheelUpsilonUpperTerm 100000000 732 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h733 : wheelUpsilonUpperTerm 100000000 733 = 100273225 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h734 : wheelUpsilonUpperTerm 100000000 734 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h735 : wheelUpsilonUpperTerm 100000000 735 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h736 : wheelUpsilonUpperTerm 100000000 736 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 704 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 704 1 = 0 := wheelUpsilonUpperBlock_step b0 h705
    have b2 : wheelUpsilonUpperBlock 100000000 704 2 = 0 := wheelUpsilonUpperBlock_step b1 h706
    have b3 : wheelUpsilonUpperBlock 100000000 704 3 = 0 := wheelUpsilonUpperBlock_step b2 h707
    have b4 : wheelUpsilonUpperBlock 100000000 704 4 = 0 := wheelUpsilonUpperBlock_step b3 h708
    have b5 : wheelUpsilonUpperBlock 100000000 704 5 = 100282486 := wheelUpsilonUpperBlock_step b4 h709
    have b6 : wheelUpsilonUpperBlock 100000000 704 6 = 100282486 := wheelUpsilonUpperBlock_step b5 h710
    have b7 : wheelUpsilonUpperBlock 100000000 704 7 = 100282486 := wheelUpsilonUpperBlock_step b6 h711
    have b8 : wheelUpsilonUpperBlock 100000000 704 8 = 100282486 := wheelUpsilonUpperBlock_step b7 h712
    have b9 : wheelUpsilonUpperBlock 100000000 704 9 = 216646123 := wheelUpsilonUpperBlock_step b8 h713
    have b10 : wheelUpsilonUpperBlock 100000000 704 10 = 216646123 := wheelUpsilonUpperBlock_step b9 h714
    have b11 : wheelUpsilonUpperBlock 100000000 704 11 = 216646123 := wheelUpsilonUpperBlock_step b10 h715
    have b12 : wheelUpsilonUpperBlock 100000000 704 12 = 216646123 := wheelUpsilonUpperBlock_step b11 h716
    have b13 : wheelUpsilonUpperBlock 100000000 704 13 = 216646123 := wheelUpsilonUpperBlock_step b12 h717
    have b14 : wheelUpsilonUpperBlock 100000000 704 14 = 216646123 := wheelUpsilonUpperBlock_step b13 h718
    have b15 : wheelUpsilonUpperBlock 100000000 704 15 = 316924675 := wheelUpsilonUpperBlock_step b14 h719
    have b16 : wheelUpsilonUpperBlock 100000000 704 16 = 316924675 := wheelUpsilonUpperBlock_step b15 h720
    have b17 : wheelUpsilonUpperBlock 100000000 704 17 = 316924675 := wheelUpsilonUpperBlock_step b16 h721
    have b18 : wheelUpsilonUpperBlock 100000000 704 18 = 316924675 := wheelUpsilonUpperBlock_step b17 h722
    have b19 : wheelUpsilonUpperBlock 100000000 704 19 = 316924675 := wheelUpsilonUpperBlock_step b18 h723
    have b20 : wheelUpsilonUpperBlock 100000000 704 20 = 316924675 := wheelUpsilonUpperBlock_step b19 h724
    have b21 : wheelUpsilonUpperBlock 100000000 704 21 = 316924675 := wheelUpsilonUpperBlock_step b20 h725
    have b22 : wheelUpsilonUpperBlock 100000000 704 22 = 316924675 := wheelUpsilonUpperBlock_step b21 h726
    have b23 : wheelUpsilonUpperBlock 100000000 704 23 = 417200158 := wheelUpsilonUpperBlock_step b22 h727
    have b24 : wheelUpsilonUpperBlock 100000000 704 24 = 417200158 := wheelUpsilonUpperBlock_step b23 h728
    have b25 : wheelUpsilonUpperBlock 100000000 704 25 = 417200158 := wheelUpsilonUpperBlock_step b24 h729
    have b26 : wheelUpsilonUpperBlock 100000000 704 26 = 417200158 := wheelUpsilonUpperBlock_step b25 h730
    have b27 : wheelUpsilonUpperBlock 100000000 704 27 = 535057301 := wheelUpsilonUpperBlock_step b26 h731
    have b28 : wheelUpsilonUpperBlock 100000000 704 28 = 535057301 := wheelUpsilonUpperBlock_step b27 h732
    have b29 : wheelUpsilonUpperBlock 100000000 704 29 = 635330526 := wheelUpsilonUpperBlock_step b28 h733
    have b30 : wheelUpsilonUpperBlock 100000000 704 30 = 635330526 := wheelUpsilonUpperBlock_step b29 h734
    have b31 : wheelUpsilonUpperBlock 100000000 704 31 = 635330526 := wheelUpsilonUpperBlock_step b30 h735
    have b32 : wheelUpsilonUpperBlock 100000000 704 32 = 635330526 := wheelUpsilonUpperBlock_step b31 h736
    exact b32
  ·
    have h737 : wheelUpsilonUpperTerm 100000000 737 = 123636364 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h738 : wheelUpsilonUpperTerm 100000000 738 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h739 : wheelUpsilonUpperTerm 100000000 739 = 100271003 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h740 : wheelUpsilonUpperTerm 100000000 740 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h741 : wheelUpsilonUpperTerm 100000000 741 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h742 : wheelUpsilonUpperTerm 100000000 742 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h743 : wheelUpsilonUpperTerm 100000000 743 = 100269542 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h744 : wheelUpsilonUpperTerm 100000000 744 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h745 : wheelUpsilonUpperTerm 100000000 745 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h746 : wheelUpsilonUpperTerm 100000000 746 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h747 : wheelUpsilonUpperTerm 100000000 747 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h748 : wheelUpsilonUpperTerm 100000000 748 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h749 : wheelUpsilonUpperTerm 100000000 749 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h750 : wheelUpsilonUpperTerm 100000000 750 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h751 : wheelUpsilonUpperTerm 100000000 751 = 100266667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [751] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h752 : wheelUpsilonUpperTerm 100000000 752 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h753 : wheelUpsilonUpperTerm 100000000 753 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h754 : wheelUpsilonUpperTerm 100000000 754 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h755 : wheelUpsilonUpperTerm 100000000 755 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h756 : wheelUpsilonUpperTerm 100000000 756 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h757 : wheelUpsilonUpperTerm 100000000 757 = 100264551 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [757] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h758 : wheelUpsilonUpperTerm 100000000 758 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h759 : wheelUpsilonUpperTerm 100000000 759 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h760 : wheelUpsilonUpperTerm 100000000 760 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h761 : wheelUpsilonUpperTerm 100000000 761 = 100263158 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [761] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h762 : wheelUpsilonUpperTerm 100000000 762 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h763 : wheelUpsilonUpperTerm 100000000 763 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h764 : wheelUpsilonUpperTerm 100000000 764 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h765 : wheelUpsilonUpperTerm 100000000 765 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h766 : wheelUpsilonUpperTerm 100000000 766 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h767 : wheelUpsilonUpperTerm 100000000 767 = 120689656 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h768 : wheelUpsilonUpperTerm 100000000 768 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 736 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 736 1 = 123636364 := wheelUpsilonUpperBlock_step b0 h737
    have b2 : wheelUpsilonUpperBlock 100000000 736 2 = 123636364 := wheelUpsilonUpperBlock_step b1 h738
    have b3 : wheelUpsilonUpperBlock 100000000 736 3 = 223907367 := wheelUpsilonUpperBlock_step b2 h739
    have b4 : wheelUpsilonUpperBlock 100000000 736 4 = 223907367 := wheelUpsilonUpperBlock_step b3 h740
    have b5 : wheelUpsilonUpperBlock 100000000 736 5 = 223907367 := wheelUpsilonUpperBlock_step b4 h741
    have b6 : wheelUpsilonUpperBlock 100000000 736 6 = 223907367 := wheelUpsilonUpperBlock_step b5 h742
    have b7 : wheelUpsilonUpperBlock 100000000 736 7 = 324176909 := wheelUpsilonUpperBlock_step b6 h743
    have b8 : wheelUpsilonUpperBlock 100000000 736 8 = 324176909 := wheelUpsilonUpperBlock_step b7 h744
    have b9 : wheelUpsilonUpperBlock 100000000 736 9 = 324176909 := wheelUpsilonUpperBlock_step b8 h745
    have b10 : wheelUpsilonUpperBlock 100000000 736 10 = 324176909 := wheelUpsilonUpperBlock_step b9 h746
    have b11 : wheelUpsilonUpperBlock 100000000 736 11 = 324176909 := wheelUpsilonUpperBlock_step b10 h747
    have b12 : wheelUpsilonUpperBlock 100000000 736 12 = 324176909 := wheelUpsilonUpperBlock_step b11 h748
    have b13 : wheelUpsilonUpperBlock 100000000 736 13 = 324176909 := wheelUpsilonUpperBlock_step b12 h749
    have b14 : wheelUpsilonUpperBlock 100000000 736 14 = 324176909 := wheelUpsilonUpperBlock_step b13 h750
    have b15 : wheelUpsilonUpperBlock 100000000 736 15 = 424443576 := wheelUpsilonUpperBlock_step b14 h751
    have b16 : wheelUpsilonUpperBlock 100000000 736 16 = 424443576 := wheelUpsilonUpperBlock_step b15 h752
    have b17 : wheelUpsilonUpperBlock 100000000 736 17 = 424443576 := wheelUpsilonUpperBlock_step b16 h753
    have b18 : wheelUpsilonUpperBlock 100000000 736 18 = 424443576 := wheelUpsilonUpperBlock_step b17 h754
    have b19 : wheelUpsilonUpperBlock 100000000 736 19 = 424443576 := wheelUpsilonUpperBlock_step b18 h755
    have b20 : wheelUpsilonUpperBlock 100000000 736 20 = 424443576 := wheelUpsilonUpperBlock_step b19 h756
    have b21 : wheelUpsilonUpperBlock 100000000 736 21 = 524708127 := wheelUpsilonUpperBlock_step b20 h757
    have b22 : wheelUpsilonUpperBlock 100000000 736 22 = 524708127 := wheelUpsilonUpperBlock_step b21 h758
    have b23 : wheelUpsilonUpperBlock 100000000 736 23 = 524708127 := wheelUpsilonUpperBlock_step b22 h759
    have b24 : wheelUpsilonUpperBlock 100000000 736 24 = 524708127 := wheelUpsilonUpperBlock_step b23 h760
    have b25 : wheelUpsilonUpperBlock 100000000 736 25 = 624971285 := wheelUpsilonUpperBlock_step b24 h761
    have b26 : wheelUpsilonUpperBlock 100000000 736 26 = 624971285 := wheelUpsilonUpperBlock_step b25 h762
    have b27 : wheelUpsilonUpperBlock 100000000 736 27 = 624971285 := wheelUpsilonUpperBlock_step b26 h763
    have b28 : wheelUpsilonUpperBlock 100000000 736 28 = 624971285 := wheelUpsilonUpperBlock_step b27 h764
    have b29 : wheelUpsilonUpperBlock 100000000 736 29 = 624971285 := wheelUpsilonUpperBlock_step b28 h765
    have b30 : wheelUpsilonUpperBlock 100000000 736 30 = 624971285 := wheelUpsilonUpperBlock_step b29 h766
    have b31 : wheelUpsilonUpperBlock 100000000 736 31 = 745660941 := wheelUpsilonUpperBlock_step b30 h767
    have b32 : wheelUpsilonUpperBlock 100000000 736 32 = 745660941 := wheelUpsilonUpperBlock_step b31 h768
    exact b32
  ·
    have h769 : wheelUpsilonUpperTerm 100000000 769 = 100260417 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [769] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h770 : wheelUpsilonUpperTerm 100000000 770 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h771 : wheelUpsilonUpperTerm 100000000 771 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h772 : wheelUpsilonUpperTerm 100000000 772 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h773 : wheelUpsilonUpperTerm 100000000 773 = 100259068 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [773] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h774 : wheelUpsilonUpperTerm 100000000 774 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h775 : wheelUpsilonUpperTerm 100000000 775 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h776 : wheelUpsilonUpperTerm 100000000 776 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h777 : wheelUpsilonUpperTerm 100000000 777 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h778 : wheelUpsilonUpperTerm 100000000 778 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h779 : wheelUpsilonUpperTerm 100000000 779 = 116666667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h780 : wheelUpsilonUpperTerm 100000000 780 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h781 : wheelUpsilonUpperTerm 100000000 781 = 123428572 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h782 : wheelUpsilonUpperTerm 100000000 782 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h783 : wheelUpsilonUpperTerm 100000000 783 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h784 : wheelUpsilonUpperTerm 100000000 784 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h785 : wheelUpsilonUpperTerm 100000000 785 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h786 : wheelUpsilonUpperTerm 100000000 786 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h787 : wheelUpsilonUpperTerm 100000000 787 = 100254453 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h788 : wheelUpsilonUpperTerm 100000000 788 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h789 : wheelUpsilonUpperTerm 100000000 789 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h790 : wheelUpsilonUpperTerm 100000000 790 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h791 : wheelUpsilonUpperTerm 100000000 791 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h792 : wheelUpsilonUpperTerm 100000000 792 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h793 : wheelUpsilonUpperTerm 100000000 793 = 120555556 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h794 : wheelUpsilonUpperTerm 100000000 794 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h795 : wheelUpsilonUpperTerm 100000000 795 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h796 : wheelUpsilonUpperTerm 100000000 796 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h797 : wheelUpsilonUpperTerm 100000000 797 = 100251257 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h798 : wheelUpsilonUpperTerm 100000000 798 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h799 : wheelUpsilonUpperTerm 100000000 799 = 117391305 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h800 : wheelUpsilonUpperTerm 100000000 800 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 768 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 768 1 = 100260417 := wheelUpsilonUpperBlock_step b0 h769
    have b2 : wheelUpsilonUpperBlock 100000000 768 2 = 100260417 := wheelUpsilonUpperBlock_step b1 h770
    have b3 : wheelUpsilonUpperBlock 100000000 768 3 = 100260417 := wheelUpsilonUpperBlock_step b2 h771
    have b4 : wheelUpsilonUpperBlock 100000000 768 4 = 100260417 := wheelUpsilonUpperBlock_step b3 h772
    have b5 : wheelUpsilonUpperBlock 100000000 768 5 = 200519485 := wheelUpsilonUpperBlock_step b4 h773
    have b6 : wheelUpsilonUpperBlock 100000000 768 6 = 200519485 := wheelUpsilonUpperBlock_step b5 h774
    have b7 : wheelUpsilonUpperBlock 100000000 768 7 = 200519485 := wheelUpsilonUpperBlock_step b6 h775
    have b8 : wheelUpsilonUpperBlock 100000000 768 8 = 200519485 := wheelUpsilonUpperBlock_step b7 h776
    have b9 : wheelUpsilonUpperBlock 100000000 768 9 = 200519485 := wheelUpsilonUpperBlock_step b8 h777
    have b10 : wheelUpsilonUpperBlock 100000000 768 10 = 200519485 := wheelUpsilonUpperBlock_step b9 h778
    have b11 : wheelUpsilonUpperBlock 100000000 768 11 = 317186152 := wheelUpsilonUpperBlock_step b10 h779
    have b12 : wheelUpsilonUpperBlock 100000000 768 12 = 317186152 := wheelUpsilonUpperBlock_step b11 h780
    have b13 : wheelUpsilonUpperBlock 100000000 768 13 = 440614724 := wheelUpsilonUpperBlock_step b12 h781
    have b14 : wheelUpsilonUpperBlock 100000000 768 14 = 440614724 := wheelUpsilonUpperBlock_step b13 h782
    have b15 : wheelUpsilonUpperBlock 100000000 768 15 = 440614724 := wheelUpsilonUpperBlock_step b14 h783
    have b16 : wheelUpsilonUpperBlock 100000000 768 16 = 440614724 := wheelUpsilonUpperBlock_step b15 h784
    have b17 : wheelUpsilonUpperBlock 100000000 768 17 = 440614724 := wheelUpsilonUpperBlock_step b16 h785
    have b18 : wheelUpsilonUpperBlock 100000000 768 18 = 440614724 := wheelUpsilonUpperBlock_step b17 h786
    have b19 : wheelUpsilonUpperBlock 100000000 768 19 = 540869177 := wheelUpsilonUpperBlock_step b18 h787
    have b20 : wheelUpsilonUpperBlock 100000000 768 20 = 540869177 := wheelUpsilonUpperBlock_step b19 h788
    have b21 : wheelUpsilonUpperBlock 100000000 768 21 = 540869177 := wheelUpsilonUpperBlock_step b20 h789
    have b22 : wheelUpsilonUpperBlock 100000000 768 22 = 540869177 := wheelUpsilonUpperBlock_step b21 h790
    have b23 : wheelUpsilonUpperBlock 100000000 768 23 = 540869177 := wheelUpsilonUpperBlock_step b22 h791
    have b24 : wheelUpsilonUpperBlock 100000000 768 24 = 540869177 := wheelUpsilonUpperBlock_step b23 h792
    have b25 : wheelUpsilonUpperBlock 100000000 768 25 = 661424733 := wheelUpsilonUpperBlock_step b24 h793
    have b26 : wheelUpsilonUpperBlock 100000000 768 26 = 661424733 := wheelUpsilonUpperBlock_step b25 h794
    have b27 : wheelUpsilonUpperBlock 100000000 768 27 = 661424733 := wheelUpsilonUpperBlock_step b26 h795
    have b28 : wheelUpsilonUpperBlock 100000000 768 28 = 661424733 := wheelUpsilonUpperBlock_step b27 h796
    have b29 : wheelUpsilonUpperBlock 100000000 768 29 = 761675990 := wheelUpsilonUpperBlock_step b28 h797
    have b30 : wheelUpsilonUpperBlock 100000000 768 30 = 761675990 := wheelUpsilonUpperBlock_step b29 h798
    have b31 : wheelUpsilonUpperBlock 100000000 768 31 = 879067295 := wheelUpsilonUpperBlock_step b30 h799
    have b32 : wheelUpsilonUpperBlock 100000000 768 32 = 879067295 := wheelUpsilonUpperBlock_step b31 h800
    exact b32
  ·
    have h801 : wheelUpsilonUpperTerm 100000000 801 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h802 : wheelUpsilonUpperTerm 100000000 802 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h803 : wheelUpsilonUpperTerm 100000000 803 = 123333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h804 : wheelUpsilonUpperTerm 100000000 804 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h805 : wheelUpsilonUpperTerm 100000000 805 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h806 : wheelUpsilonUpperTerm 100000000 806 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h807 : wheelUpsilonUpperTerm 100000000 807 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h808 : wheelUpsilonUpperTerm 100000000 808 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h809 : wheelUpsilonUpperTerm 100000000 809 = 100247525 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [809] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h810 : wheelUpsilonUpperTerm 100000000 810 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h811 : wheelUpsilonUpperTerm 100000000 811 = 100246914 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h812 : wheelUpsilonUpperTerm 100000000 812 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h813 : wheelUpsilonUpperTerm 100000000 813 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h814 : wheelUpsilonUpperTerm 100000000 814 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h815 : wheelUpsilonUpperTerm 100000000 815 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h816 : wheelUpsilonUpperTerm 100000000 816 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h817 : wheelUpsilonUpperTerm 100000000 817 = 116402117 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h818 : wheelUpsilonUpperTerm 100000000 818 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h819 : wheelUpsilonUpperTerm 100000000 819 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h820 : wheelUpsilonUpperTerm 100000000 820 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h821 : wheelUpsilonUpperTerm 100000000 821 = 100243903 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [821] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h822 : wheelUpsilonUpperTerm 100000000 822 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h823 : wheelUpsilonUpperTerm 100000000 823 = 100243310 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h824 : wheelUpsilonUpperTerm 100000000 824 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h825 : wheelUpsilonUpperTerm 100000000 825 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h826 : wheelUpsilonUpperTerm 100000000 826 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h827 : wheelUpsilonUpperTerm 100000000 827 = 100242131 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [827] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h828 : wheelUpsilonUpperTerm 100000000 828 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 800 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 800 1 = 0 := wheelUpsilonUpperBlock_step b0 h801
    have b2 : wheelUpsilonUpperBlock 100000000 800 2 = 0 := wheelUpsilonUpperBlock_step b1 h802
    have b3 : wheelUpsilonUpperBlock 100000000 800 3 = 123333334 := wheelUpsilonUpperBlock_step b2 h803
    have b4 : wheelUpsilonUpperBlock 100000000 800 4 = 123333334 := wheelUpsilonUpperBlock_step b3 h804
    have b5 : wheelUpsilonUpperBlock 100000000 800 5 = 123333334 := wheelUpsilonUpperBlock_step b4 h805
    have b6 : wheelUpsilonUpperBlock 100000000 800 6 = 123333334 := wheelUpsilonUpperBlock_step b5 h806
    have b7 : wheelUpsilonUpperBlock 100000000 800 7 = 123333334 := wheelUpsilonUpperBlock_step b6 h807
    have b8 : wheelUpsilonUpperBlock 100000000 800 8 = 123333334 := wheelUpsilonUpperBlock_step b7 h808
    have b9 : wheelUpsilonUpperBlock 100000000 800 9 = 223580859 := wheelUpsilonUpperBlock_step b8 h809
    have b10 : wheelUpsilonUpperBlock 100000000 800 10 = 223580859 := wheelUpsilonUpperBlock_step b9 h810
    have b11 : wheelUpsilonUpperBlock 100000000 800 11 = 323827773 := wheelUpsilonUpperBlock_step b10 h811
    have b12 : wheelUpsilonUpperBlock 100000000 800 12 = 323827773 := wheelUpsilonUpperBlock_step b11 h812
    have b13 : wheelUpsilonUpperBlock 100000000 800 13 = 323827773 := wheelUpsilonUpperBlock_step b12 h813
    have b14 : wheelUpsilonUpperBlock 100000000 800 14 = 323827773 := wheelUpsilonUpperBlock_step b13 h814
    have b15 : wheelUpsilonUpperBlock 100000000 800 15 = 323827773 := wheelUpsilonUpperBlock_step b14 h815
    have b16 : wheelUpsilonUpperBlock 100000000 800 16 = 323827773 := wheelUpsilonUpperBlock_step b15 h816
    have b17 : wheelUpsilonUpperBlock 100000000 800 17 = 440229890 := wheelUpsilonUpperBlock_step b16 h817
    have b18 : wheelUpsilonUpperBlock 100000000 800 18 = 440229890 := wheelUpsilonUpperBlock_step b17 h818
    have b19 : wheelUpsilonUpperBlock 100000000 800 19 = 440229890 := wheelUpsilonUpperBlock_step b18 h819
    have b20 : wheelUpsilonUpperBlock 100000000 800 20 = 440229890 := wheelUpsilonUpperBlock_step b19 h820
    have b21 : wheelUpsilonUpperBlock 100000000 800 21 = 540473793 := wheelUpsilonUpperBlock_step b20 h821
    have b22 : wheelUpsilonUpperBlock 100000000 800 22 = 540473793 := wheelUpsilonUpperBlock_step b21 h822
    have b23 : wheelUpsilonUpperBlock 100000000 800 23 = 640717103 := wheelUpsilonUpperBlock_step b22 h823
    have b24 : wheelUpsilonUpperBlock 100000000 800 24 = 640717103 := wheelUpsilonUpperBlock_step b23 h824
    have b25 : wheelUpsilonUpperBlock 100000000 800 25 = 640717103 := wheelUpsilonUpperBlock_step b24 h825
    have b26 : wheelUpsilonUpperBlock 100000000 800 26 = 640717103 := wheelUpsilonUpperBlock_step b25 h826
    have b27 : wheelUpsilonUpperBlock 100000000 800 27 = 740959234 := wheelUpsilonUpperBlock_step b26 h827
    have b28 : wheelUpsilonUpperBlock 100000000 800 28 = 740959234 := wheelUpsilonUpperBlock_step b27 h828
    exact b28
  ·
    have h829 : wheelUpsilonUpperTerm 100000000 829 = 100241546 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [829] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h830 : wheelUpsilonUpperTerm 100000000 830 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h831 : wheelUpsilonUpperTerm 100000000 831 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h832 : wheelUpsilonUpperTerm 100000000 832 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 828 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 828 1 = 100241546 := wheelUpsilonUpperBlock_step b0 h829
    have b2 : wheelUpsilonUpperBlock 100000000 828 2 = 100241546 := wheelUpsilonUpperBlock_step b1 h830
    have b3 : wheelUpsilonUpperBlock 100000000 828 3 = 100241546 := wheelUpsilonUpperBlock_step b2 h831
    have b4 : wheelUpsilonUpperBlock 100000000 828 4 = 100241546 := wheelUpsilonUpperBlock_step b3 h832
    exact b4
  ·
    have h833 : wheelUpsilonUpperTerm 100000000 833 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h834 : wheelUpsilonUpperTerm 100000000 834 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h835 : wheelUpsilonUpperTerm 100000000 835 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h836 : wheelUpsilonUpperTerm 100000000 836 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h837 : wheelUpsilonUpperTerm 100000000 837 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h838 : wheelUpsilonUpperTerm 100000000 838 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h839 : wheelUpsilonUpperTerm 100000000 839 = 100238664 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [839] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h840 : wheelUpsilonUpperTerm 100000000 840 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h841 : wheelUpsilonUpperTerm 100000000 841 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h842 : wheelUpsilonUpperTerm 100000000 842 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h843 : wheelUpsilonUpperTerm 100000000 843 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h844 : wheelUpsilonUpperTerm 100000000 844 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h845 : wheelUpsilonUpperTerm 100000000 845 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h846 : wheelUpsilonUpperTerm 100000000 846 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h847 : wheelUpsilonUpperTerm 100000000 847 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h848 : wheelUpsilonUpperTerm 100000000 848 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h849 : wheelUpsilonUpperTerm 100000000 849 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h850 : wheelUpsilonUpperTerm 100000000 850 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h851 : wheelUpsilonUpperTerm 100000000 851 = 115151516 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h852 : wheelUpsilonUpperTerm 100000000 852 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h853 : wheelUpsilonUpperTerm 100000000 853 = 100234742 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [853] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h854 : wheelUpsilonUpperTerm 100000000 854 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h855 : wheelUpsilonUpperTerm 100000000 855 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h856 : wheelUpsilonUpperTerm 100000000 856 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h857 : wheelUpsilonUpperTerm 100000000 857 = 100233645 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h858 : wheelUpsilonUpperTerm 100000000 858 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h859 : wheelUpsilonUpperTerm 100000000 859 = 100233101 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [859] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h860 : wheelUpsilonUpperTerm 100000000 860 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h861 : wheelUpsilonUpperTerm 100000000 861 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h862 : wheelUpsilonUpperTerm 100000000 862 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h863 : wheelUpsilonUpperTerm 100000000 863 = 100232019 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [863] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h864 : wheelUpsilonUpperTerm 100000000 864 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 832 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 832 1 = 0 := wheelUpsilonUpperBlock_step b0 h833
    have b2 : wheelUpsilonUpperBlock 100000000 832 2 = 0 := wheelUpsilonUpperBlock_step b1 h834
    have b3 : wheelUpsilonUpperBlock 100000000 832 3 = 0 := wheelUpsilonUpperBlock_step b2 h835
    have b4 : wheelUpsilonUpperBlock 100000000 832 4 = 0 := wheelUpsilonUpperBlock_step b3 h836
    have b5 : wheelUpsilonUpperBlock 100000000 832 5 = 0 := wheelUpsilonUpperBlock_step b4 h837
    have b6 : wheelUpsilonUpperBlock 100000000 832 6 = 0 := wheelUpsilonUpperBlock_step b5 h838
    have b7 : wheelUpsilonUpperBlock 100000000 832 7 = 100238664 := wheelUpsilonUpperBlock_step b6 h839
    have b8 : wheelUpsilonUpperBlock 100000000 832 8 = 100238664 := wheelUpsilonUpperBlock_step b7 h840
    have b9 : wheelUpsilonUpperBlock 100000000 832 9 = 100238664 := wheelUpsilonUpperBlock_step b8 h841
    have b10 : wheelUpsilonUpperBlock 100000000 832 10 = 100238664 := wheelUpsilonUpperBlock_step b9 h842
    have b11 : wheelUpsilonUpperBlock 100000000 832 11 = 100238664 := wheelUpsilonUpperBlock_step b10 h843
    have b12 : wheelUpsilonUpperBlock 100000000 832 12 = 100238664 := wheelUpsilonUpperBlock_step b11 h844
    have b13 : wheelUpsilonUpperBlock 100000000 832 13 = 100238664 := wheelUpsilonUpperBlock_step b12 h845
    have b14 : wheelUpsilonUpperBlock 100000000 832 14 = 100238664 := wheelUpsilonUpperBlock_step b13 h846
    have b15 : wheelUpsilonUpperBlock 100000000 832 15 = 100238664 := wheelUpsilonUpperBlock_step b14 h847
    have b16 : wheelUpsilonUpperBlock 100000000 832 16 = 100238664 := wheelUpsilonUpperBlock_step b15 h848
    have b17 : wheelUpsilonUpperBlock 100000000 832 17 = 100238664 := wheelUpsilonUpperBlock_step b16 h849
    have b18 : wheelUpsilonUpperBlock 100000000 832 18 = 100238664 := wheelUpsilonUpperBlock_step b17 h850
    have b19 : wheelUpsilonUpperBlock 100000000 832 19 = 215390180 := wheelUpsilonUpperBlock_step b18 h851
    have b20 : wheelUpsilonUpperBlock 100000000 832 20 = 215390180 := wheelUpsilonUpperBlock_step b19 h852
    have b21 : wheelUpsilonUpperBlock 100000000 832 21 = 315624922 := wheelUpsilonUpperBlock_step b20 h853
    have b22 : wheelUpsilonUpperBlock 100000000 832 22 = 315624922 := wheelUpsilonUpperBlock_step b21 h854
    have b23 : wheelUpsilonUpperBlock 100000000 832 23 = 315624922 := wheelUpsilonUpperBlock_step b22 h855
    have b24 : wheelUpsilonUpperBlock 100000000 832 24 = 315624922 := wheelUpsilonUpperBlock_step b23 h856
    have b25 : wheelUpsilonUpperBlock 100000000 832 25 = 415858567 := wheelUpsilonUpperBlock_step b24 h857
    have b26 : wheelUpsilonUpperBlock 100000000 832 26 = 415858567 := wheelUpsilonUpperBlock_step b25 h858
    have b27 : wheelUpsilonUpperBlock 100000000 832 27 = 516091668 := wheelUpsilonUpperBlock_step b26 h859
    have b28 : wheelUpsilonUpperBlock 100000000 832 28 = 516091668 := wheelUpsilonUpperBlock_step b27 h860
    have b29 : wheelUpsilonUpperBlock 100000000 832 29 = 516091668 := wheelUpsilonUpperBlock_step b28 h861
    have b30 : wheelUpsilonUpperBlock 100000000 832 30 = 516091668 := wheelUpsilonUpperBlock_step b29 h862
    have b31 : wheelUpsilonUpperBlock 100000000 832 31 = 616323687 := wheelUpsilonUpperBlock_step b30 h863
    have b32 : wheelUpsilonUpperBlock 100000000 832 32 = 616323687 := wheelUpsilonUpperBlock_step b31 h864
    exact b32
  ·
    have h865 : wheelUpsilonUpperTerm 100000000 865 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h866 : wheelUpsilonUpperTerm 100000000 866 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h867 : wheelUpsilonUpperTerm 100000000 867 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h868 : wheelUpsilonUpperTerm 100000000 868 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h869 : wheelUpsilonUpperTerm 100000000 869 = 123076924 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h870 : wheelUpsilonUpperTerm 100000000 870 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h871 : wheelUpsilonUpperTerm 100000000 871 = 120202021 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h872 : wheelUpsilonUpperTerm 100000000 872 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h873 : wheelUpsilonUpperTerm 100000000 873 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h874 : wheelUpsilonUpperTerm 100000000 874 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h875 : wheelUpsilonUpperTerm 100000000 875 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h876 : wheelUpsilonUpperTerm 100000000 876 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h877 : wheelUpsilonUpperTerm 100000000 877 = 100228311 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h878 : wheelUpsilonUpperTerm 100000000 878 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h879 : wheelUpsilonUpperTerm 100000000 879 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h880 : wheelUpsilonUpperTerm 100000000 880 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h881 : wheelUpsilonUpperTerm 100000000 881 = 100227273 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [881] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h882 : wheelUpsilonUpperTerm 100000000 882 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h883 : wheelUpsilonUpperTerm 100000000 883 = 100226758 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [883] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h884 : wheelUpsilonUpperTerm 100000000 884 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h885 : wheelUpsilonUpperTerm 100000000 885 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h886 : wheelUpsilonUpperTerm 100000000 886 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h887 : wheelUpsilonUpperTerm 100000000 887 = 100225734 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h888 : wheelUpsilonUpperTerm 100000000 888 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h889 : wheelUpsilonUpperTerm 100000000 889 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h890 : wheelUpsilonUpperTerm 100000000 890 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h891 : wheelUpsilonUpperTerm 100000000 891 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h892 : wheelUpsilonUpperTerm 100000000 892 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h893 : wheelUpsilonUpperTerm 100000000 893 = 115942029 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h894 : wheelUpsilonUpperTerm 100000000 894 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h895 : wheelUpsilonUpperTerm 100000000 895 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h896 : wheelUpsilonUpperTerm 100000000 896 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 864 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 864 1 = 0 := wheelUpsilonUpperBlock_step b0 h865
    have b2 : wheelUpsilonUpperBlock 100000000 864 2 = 0 := wheelUpsilonUpperBlock_step b1 h866
    have b3 : wheelUpsilonUpperBlock 100000000 864 3 = 0 := wheelUpsilonUpperBlock_step b2 h867
    have b4 : wheelUpsilonUpperBlock 100000000 864 4 = 0 := wheelUpsilonUpperBlock_step b3 h868
    have b5 : wheelUpsilonUpperBlock 100000000 864 5 = 123076924 := wheelUpsilonUpperBlock_step b4 h869
    have b6 : wheelUpsilonUpperBlock 100000000 864 6 = 123076924 := wheelUpsilonUpperBlock_step b5 h870
    have b7 : wheelUpsilonUpperBlock 100000000 864 7 = 243278945 := wheelUpsilonUpperBlock_step b6 h871
    have b8 : wheelUpsilonUpperBlock 100000000 864 8 = 243278945 := wheelUpsilonUpperBlock_step b7 h872
    have b9 : wheelUpsilonUpperBlock 100000000 864 9 = 243278945 := wheelUpsilonUpperBlock_step b8 h873
    have b10 : wheelUpsilonUpperBlock 100000000 864 10 = 243278945 := wheelUpsilonUpperBlock_step b9 h874
    have b11 : wheelUpsilonUpperBlock 100000000 864 11 = 243278945 := wheelUpsilonUpperBlock_step b10 h875
    have b12 : wheelUpsilonUpperBlock 100000000 864 12 = 243278945 := wheelUpsilonUpperBlock_step b11 h876
    have b13 : wheelUpsilonUpperBlock 100000000 864 13 = 343507256 := wheelUpsilonUpperBlock_step b12 h877
    have b14 : wheelUpsilonUpperBlock 100000000 864 14 = 343507256 := wheelUpsilonUpperBlock_step b13 h878
    have b15 : wheelUpsilonUpperBlock 100000000 864 15 = 343507256 := wheelUpsilonUpperBlock_step b14 h879
    have b16 : wheelUpsilonUpperBlock 100000000 864 16 = 343507256 := wheelUpsilonUpperBlock_step b15 h880
    have b17 : wheelUpsilonUpperBlock 100000000 864 17 = 443734529 := wheelUpsilonUpperBlock_step b16 h881
    have b18 : wheelUpsilonUpperBlock 100000000 864 18 = 443734529 := wheelUpsilonUpperBlock_step b17 h882
    have b19 : wheelUpsilonUpperBlock 100000000 864 19 = 543961287 := wheelUpsilonUpperBlock_step b18 h883
    have b20 : wheelUpsilonUpperBlock 100000000 864 20 = 543961287 := wheelUpsilonUpperBlock_step b19 h884
    have b21 : wheelUpsilonUpperBlock 100000000 864 21 = 543961287 := wheelUpsilonUpperBlock_step b20 h885
    have b22 : wheelUpsilonUpperBlock 100000000 864 22 = 543961287 := wheelUpsilonUpperBlock_step b21 h886
    have b23 : wheelUpsilonUpperBlock 100000000 864 23 = 644187021 := wheelUpsilonUpperBlock_step b22 h887
    have b24 : wheelUpsilonUpperBlock 100000000 864 24 = 644187021 := wheelUpsilonUpperBlock_step b23 h888
    have b25 : wheelUpsilonUpperBlock 100000000 864 25 = 644187021 := wheelUpsilonUpperBlock_step b24 h889
    have b26 : wheelUpsilonUpperBlock 100000000 864 26 = 644187021 := wheelUpsilonUpperBlock_step b25 h890
    have b27 : wheelUpsilonUpperBlock 100000000 864 27 = 644187021 := wheelUpsilonUpperBlock_step b26 h891
    have b28 : wheelUpsilonUpperBlock 100000000 864 28 = 644187021 := wheelUpsilonUpperBlock_step b27 h892
    have b29 : wheelUpsilonUpperBlock 100000000 864 29 = 760129050 := wheelUpsilonUpperBlock_step b28 h893
    have b30 : wheelUpsilonUpperBlock 100000000 864 30 = 760129050 := wheelUpsilonUpperBlock_step b29 h894
    have b31 : wheelUpsilonUpperBlock 100000000 864 31 = 760129050 := wheelUpsilonUpperBlock_step b30 h895
    have b32 : wheelUpsilonUpperBlock 100000000 864 32 = 760129050 := wheelUpsilonUpperBlock_step b31 h896
    exact b32

end Subcubic.Wheel210.UpsilonFinite
