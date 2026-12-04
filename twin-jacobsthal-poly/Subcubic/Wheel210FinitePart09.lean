import Subcubic.Wheel210FinitePart08

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_09 :
    wheelScaledBlock 100000000 704 38 = 1142210 ∧
    wheelScaledBlock 100000000 742 26 = 675634 ∧
    wheelScaledBlock 100000000 768 64 = 2072920 ∧
    wheelScaledBlock 100000000 832 22 = 362963 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h705 : wheelScaledTerm 100000000 705 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h706 : wheelScaledTerm 100000000 706 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h707 : wheelScaledTerm 100000000 707 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h708 : wheelScaledTerm 100000000 708 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h709 : wheelScaledTerm 100000000 709 = 141242 := by
      rw [wheelScaledTerm_of_factors _ _ [709] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h710 : wheelScaledTerm 100000000 710 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h711 : wheelScaledTerm 100000000 711 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h712 : wheelScaledTerm 100000000 712 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h713 : wheelScaledTerm 100000000 713 = 151515 := by
      rw [wheelScaledTerm_of_factors _ _ [23,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h714 : wheelScaledTerm 100000000 714 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h715 : wheelScaledTerm 100000000 715 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h716 : wheelScaledTerm 100000000 716 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h717 : wheelScaledTerm 100000000 717 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h718 : wheelScaledTerm 100000000 718 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h719 : wheelScaledTerm 100000000 719 = 139275 := by
      rw [wheelScaledTerm_of_factors _ _ [719] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h720 : wheelScaledTerm 100000000 720 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h721 : wheelScaledTerm 100000000 721 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h722 : wheelScaledTerm 100000000 722 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h723 : wheelScaledTerm 100000000 723 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h724 : wheelScaledTerm 100000000 724 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h725 : wheelScaledTerm 100000000 725 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h726 : wheelScaledTerm 100000000 726 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h727 : wheelScaledTerm 100000000 727 = 137741 := by
      rw [wheelScaledTerm_of_factors _ _ [727] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h728 : wheelScaledTerm 100000000 728 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h729 : wheelScaledTerm 100000000 729 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h730 : wheelScaledTerm 100000000 730 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h731 : wheelScaledTerm 100000000 731 = 148809 := by
      rw [wheelScaledTerm_of_factors _ _ [17,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h732 : wheelScaledTerm 100000000 732 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h733 : wheelScaledTerm 100000000 733 = 136612 := by
      rw [wheelScaledTerm_of_factors _ _ [733] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h734 : wheelScaledTerm 100000000 734 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h735 : wheelScaledTerm 100000000 735 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h736 : wheelScaledTerm 100000000 736 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h737 : wheelScaledTerm 100000000 737 = 151515 := by
      rw [wheelScaledTerm_of_factors _ _ [11,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h738 : wheelScaledTerm 100000000 738 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h739 : wheelScaledTerm 100000000 739 = 135501 := by
      rw [wheelScaledTerm_of_factors _ _ [739] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h740 : wheelScaledTerm 100000000 740 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h741 : wheelScaledTerm 100000000 741 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h742 : wheelScaledTerm 100000000 742 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 704 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 704 1 = 0 := wheelScaledBlock_step b0 h705
    have b2 : wheelScaledBlock 100000000 704 2 = 0 := wheelScaledBlock_step b1 h706
    have b3 : wheelScaledBlock 100000000 704 3 = 0 := wheelScaledBlock_step b2 h707
    have b4 : wheelScaledBlock 100000000 704 4 = 0 := wheelScaledBlock_step b3 h708
    have b5 : wheelScaledBlock 100000000 704 5 = 141242 := wheelScaledBlock_step b4 h709
    have b6 : wheelScaledBlock 100000000 704 6 = 141242 := wheelScaledBlock_step b5 h710
    have b7 : wheelScaledBlock 100000000 704 7 = 141242 := wheelScaledBlock_step b6 h711
    have b8 : wheelScaledBlock 100000000 704 8 = 141242 := wheelScaledBlock_step b7 h712
    have b9 : wheelScaledBlock 100000000 704 9 = 292757 := wheelScaledBlock_step b8 h713
    have b10 : wheelScaledBlock 100000000 704 10 = 292757 := wheelScaledBlock_step b9 h714
    have b11 : wheelScaledBlock 100000000 704 11 = 292757 := wheelScaledBlock_step b10 h715
    have b12 : wheelScaledBlock 100000000 704 12 = 292757 := wheelScaledBlock_step b11 h716
    have b13 : wheelScaledBlock 100000000 704 13 = 292757 := wheelScaledBlock_step b12 h717
    have b14 : wheelScaledBlock 100000000 704 14 = 292757 := wheelScaledBlock_step b13 h718
    have b15 : wheelScaledBlock 100000000 704 15 = 432032 := wheelScaledBlock_step b14 h719
    have b16 : wheelScaledBlock 100000000 704 16 = 432032 := wheelScaledBlock_step b15 h720
    have b17 : wheelScaledBlock 100000000 704 17 = 432032 := wheelScaledBlock_step b16 h721
    have b18 : wheelScaledBlock 100000000 704 18 = 432032 := wheelScaledBlock_step b17 h722
    have b19 : wheelScaledBlock 100000000 704 19 = 432032 := wheelScaledBlock_step b18 h723
    have b20 : wheelScaledBlock 100000000 704 20 = 432032 := wheelScaledBlock_step b19 h724
    have b21 : wheelScaledBlock 100000000 704 21 = 432032 := wheelScaledBlock_step b20 h725
    have b22 : wheelScaledBlock 100000000 704 22 = 432032 := wheelScaledBlock_step b21 h726
    have b23 : wheelScaledBlock 100000000 704 23 = 569773 := wheelScaledBlock_step b22 h727
    have b24 : wheelScaledBlock 100000000 704 24 = 569773 := wheelScaledBlock_step b23 h728
    have b25 : wheelScaledBlock 100000000 704 25 = 569773 := wheelScaledBlock_step b24 h729
    have b26 : wheelScaledBlock 100000000 704 26 = 569773 := wheelScaledBlock_step b25 h730
    have b27 : wheelScaledBlock 100000000 704 27 = 718582 := wheelScaledBlock_step b26 h731
    have b28 : wheelScaledBlock 100000000 704 28 = 718582 := wheelScaledBlock_step b27 h732
    have b29 : wheelScaledBlock 100000000 704 29 = 855194 := wheelScaledBlock_step b28 h733
    have b30 : wheelScaledBlock 100000000 704 30 = 855194 := wheelScaledBlock_step b29 h734
    have b31 : wheelScaledBlock 100000000 704 31 = 855194 := wheelScaledBlock_step b30 h735
    have b32 : wheelScaledBlock 100000000 704 32 = 855194 := wheelScaledBlock_step b31 h736
    have b33 : wheelScaledBlock 100000000 704 33 = 1006709 := wheelScaledBlock_step b32 h737
    have b34 : wheelScaledBlock 100000000 704 34 = 1006709 := wheelScaledBlock_step b33 h738
    have b35 : wheelScaledBlock 100000000 704 35 = 1142210 := wheelScaledBlock_step b34 h739
    have b36 : wheelScaledBlock 100000000 704 36 = 1142210 := wheelScaledBlock_step b35 h740
    have b37 : wheelScaledBlock 100000000 704 37 = 1142210 := wheelScaledBlock_step b36 h741
    have b38 : wheelScaledBlock 100000000 704 38 = 1142210 := wheelScaledBlock_step b37 h742
    exact b38
  ·
    have h743 : wheelScaledTerm 100000000 743 = 134770 := by
      rw [wheelScaledTerm_of_factors _ _ [743] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h744 : wheelScaledTerm 100000000 744 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h745 : wheelScaledTerm 100000000 745 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h746 : wheelScaledTerm 100000000 746 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h747 : wheelScaledTerm 100000000 747 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h748 : wheelScaledTerm 100000000 748 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h749 : wheelScaledTerm 100000000 749 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h750 : wheelScaledTerm 100000000 750 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h751 : wheelScaledTerm 100000000 751 = 133333 := by
      rw [wheelScaledTerm_of_factors _ _ [751] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h752 : wheelScaledTerm 100000000 752 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h753 : wheelScaledTerm 100000000 753 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h754 : wheelScaledTerm 100000000 754 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h755 : wheelScaledTerm 100000000 755 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h756 : wheelScaledTerm 100000000 756 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h757 : wheelScaledTerm 100000000 757 = 132275 := by
      rw [wheelScaledTerm_of_factors _ _ [757] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h758 : wheelScaledTerm 100000000 758 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h759 : wheelScaledTerm 100000000 759 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h760 : wheelScaledTerm 100000000 760 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h761 : wheelScaledTerm 100000000 761 = 131578 := by
      rw [wheelScaledTerm_of_factors _ _ [761] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h762 : wheelScaledTerm 100000000 762 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h763 : wheelScaledTerm 100000000 763 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h764 : wheelScaledTerm 100000000 764 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h765 : wheelScaledTerm 100000000 765 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h766 : wheelScaledTerm 100000000 766 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h767 : wheelScaledTerm 100000000 767 = 143678 := by
      rw [wheelScaledTerm_of_factors _ _ [13,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h768 : wheelScaledTerm 100000000 768 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 742 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 742 1 = 134770 := wheelScaledBlock_step b0 h743
    have b2 : wheelScaledBlock 100000000 742 2 = 134770 := wheelScaledBlock_step b1 h744
    have b3 : wheelScaledBlock 100000000 742 3 = 134770 := wheelScaledBlock_step b2 h745
    have b4 : wheelScaledBlock 100000000 742 4 = 134770 := wheelScaledBlock_step b3 h746
    have b5 : wheelScaledBlock 100000000 742 5 = 134770 := wheelScaledBlock_step b4 h747
    have b6 : wheelScaledBlock 100000000 742 6 = 134770 := wheelScaledBlock_step b5 h748
    have b7 : wheelScaledBlock 100000000 742 7 = 134770 := wheelScaledBlock_step b6 h749
    have b8 : wheelScaledBlock 100000000 742 8 = 134770 := wheelScaledBlock_step b7 h750
    have b9 : wheelScaledBlock 100000000 742 9 = 268103 := wheelScaledBlock_step b8 h751
    have b10 : wheelScaledBlock 100000000 742 10 = 268103 := wheelScaledBlock_step b9 h752
    have b11 : wheelScaledBlock 100000000 742 11 = 268103 := wheelScaledBlock_step b10 h753
    have b12 : wheelScaledBlock 100000000 742 12 = 268103 := wheelScaledBlock_step b11 h754
    have b13 : wheelScaledBlock 100000000 742 13 = 268103 := wheelScaledBlock_step b12 h755
    have b14 : wheelScaledBlock 100000000 742 14 = 268103 := wheelScaledBlock_step b13 h756
    have b15 : wheelScaledBlock 100000000 742 15 = 400378 := wheelScaledBlock_step b14 h757
    have b16 : wheelScaledBlock 100000000 742 16 = 400378 := wheelScaledBlock_step b15 h758
    have b17 : wheelScaledBlock 100000000 742 17 = 400378 := wheelScaledBlock_step b16 h759
    have b18 : wheelScaledBlock 100000000 742 18 = 400378 := wheelScaledBlock_step b17 h760
    have b19 : wheelScaledBlock 100000000 742 19 = 531956 := wheelScaledBlock_step b18 h761
    have b20 : wheelScaledBlock 100000000 742 20 = 531956 := wheelScaledBlock_step b19 h762
    have b21 : wheelScaledBlock 100000000 742 21 = 531956 := wheelScaledBlock_step b20 h763
    have b22 : wheelScaledBlock 100000000 742 22 = 531956 := wheelScaledBlock_step b21 h764
    have b23 : wheelScaledBlock 100000000 742 23 = 531956 := wheelScaledBlock_step b22 h765
    have b24 : wheelScaledBlock 100000000 742 24 = 531956 := wheelScaledBlock_step b23 h766
    have b25 : wheelScaledBlock 100000000 742 25 = 675634 := wheelScaledBlock_step b24 h767
    have b26 : wheelScaledBlock 100000000 742 26 = 675634 := wheelScaledBlock_step b25 h768
    exact b26
  ·
    have h769 : wheelScaledTerm 100000000 769 = 130208 := by
      rw [wheelScaledTerm_of_factors _ _ [769] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h770 : wheelScaledTerm 100000000 770 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h771 : wheelScaledTerm 100000000 771 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h772 : wheelScaledTerm 100000000 772 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h773 : wheelScaledTerm 100000000 773 = 129533 := by
      rw [wheelScaledTerm_of_factors _ _ [773] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h774 : wheelScaledTerm 100000000 774 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h775 : wheelScaledTerm 100000000 775 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h776 : wheelScaledTerm 100000000 776 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h777 : wheelScaledTerm 100000000 777 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h778 : wheelScaledTerm 100000000 778 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h779 : wheelScaledTerm 100000000 779 = 138888 := by
      rw [wheelScaledTerm_of_factors _ _ [19,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h780 : wheelScaledTerm 100000000 780 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h781 : wheelScaledTerm 100000000 781 = 142857 := by
      rw [wheelScaledTerm_of_factors _ _ [11,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h782 : wheelScaledTerm 100000000 782 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h783 : wheelScaledTerm 100000000 783 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h784 : wheelScaledTerm 100000000 784 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h785 : wheelScaledTerm 100000000 785 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h786 : wheelScaledTerm 100000000 786 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h787 : wheelScaledTerm 100000000 787 = 127226 := by
      rw [wheelScaledTerm_of_factors _ _ [787] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h788 : wheelScaledTerm 100000000 788 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h789 : wheelScaledTerm 100000000 789 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h790 : wheelScaledTerm 100000000 790 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h791 : wheelScaledTerm 100000000 791 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h792 : wheelScaledTerm 100000000 792 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h793 : wheelScaledTerm 100000000 793 = 138888 := by
      rw [wheelScaledTerm_of_factors _ _ [13,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h794 : wheelScaledTerm 100000000 794 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h795 : wheelScaledTerm 100000000 795 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h796 : wheelScaledTerm 100000000 796 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h797 : wheelScaledTerm 100000000 797 = 125628 := by
      rw [wheelScaledTerm_of_factors _ _ [797] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h798 : wheelScaledTerm 100000000 798 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h799 : wheelScaledTerm 100000000 799 = 135869 := by
      rw [wheelScaledTerm_of_factors _ _ [17,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h800 : wheelScaledTerm 100000000 800 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h801 : wheelScaledTerm 100000000 801 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h802 : wheelScaledTerm 100000000 802 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h803 : wheelScaledTerm 100000000 803 = 138888 := by
      rw [wheelScaledTerm_of_factors _ _ [11,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h804 : wheelScaledTerm 100000000 804 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h805 : wheelScaledTerm 100000000 805 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h806 : wheelScaledTerm 100000000 806 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h807 : wheelScaledTerm 100000000 807 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h808 : wheelScaledTerm 100000000 808 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h809 : wheelScaledTerm 100000000 809 = 123762 := by
      rw [wheelScaledTerm_of_factors _ _ [809] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h810 : wheelScaledTerm 100000000 810 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h811 : wheelScaledTerm 100000000 811 = 123456 := by
      rw [wheelScaledTerm_of_factors _ _ [811] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h812 : wheelScaledTerm 100000000 812 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h813 : wheelScaledTerm 100000000 813 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h814 : wheelScaledTerm 100000000 814 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h815 : wheelScaledTerm 100000000 815 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h816 : wheelScaledTerm 100000000 816 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h817 : wheelScaledTerm 100000000 817 = 132275 := by
      rw [wheelScaledTerm_of_factors _ _ [19,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h818 : wheelScaledTerm 100000000 818 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h819 : wheelScaledTerm 100000000 819 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h820 : wheelScaledTerm 100000000 820 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h821 : wheelScaledTerm 100000000 821 = 121951 := by
      rw [wheelScaledTerm_of_factors _ _ [821] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h822 : wheelScaledTerm 100000000 822 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h823 : wheelScaledTerm 100000000 823 = 121654 := by
      rw [wheelScaledTerm_of_factors _ _ [823] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h824 : wheelScaledTerm 100000000 824 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h825 : wheelScaledTerm 100000000 825 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h826 : wheelScaledTerm 100000000 826 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h827 : wheelScaledTerm 100000000 827 = 121065 := by
      rw [wheelScaledTerm_of_factors _ _ [827] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h828 : wheelScaledTerm 100000000 828 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h829 : wheelScaledTerm 100000000 829 = 120772 := by
      rw [wheelScaledTerm_of_factors _ _ [829] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h830 : wheelScaledTerm 100000000 830 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h831 : wheelScaledTerm 100000000 831 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h832 : wheelScaledTerm 100000000 832 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 768 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 768 1 = 130208 := wheelScaledBlock_step b0 h769
    have b2 : wheelScaledBlock 100000000 768 2 = 130208 := wheelScaledBlock_step b1 h770
    have b3 : wheelScaledBlock 100000000 768 3 = 130208 := wheelScaledBlock_step b2 h771
    have b4 : wheelScaledBlock 100000000 768 4 = 130208 := wheelScaledBlock_step b3 h772
    have b5 : wheelScaledBlock 100000000 768 5 = 259741 := wheelScaledBlock_step b4 h773
    have b6 : wheelScaledBlock 100000000 768 6 = 259741 := wheelScaledBlock_step b5 h774
    have b7 : wheelScaledBlock 100000000 768 7 = 259741 := wheelScaledBlock_step b6 h775
    have b8 : wheelScaledBlock 100000000 768 8 = 259741 := wheelScaledBlock_step b7 h776
    have b9 : wheelScaledBlock 100000000 768 9 = 259741 := wheelScaledBlock_step b8 h777
    have b10 : wheelScaledBlock 100000000 768 10 = 259741 := wheelScaledBlock_step b9 h778
    have b11 : wheelScaledBlock 100000000 768 11 = 398629 := wheelScaledBlock_step b10 h779
    have b12 : wheelScaledBlock 100000000 768 12 = 398629 := wheelScaledBlock_step b11 h780
    have b13 : wheelScaledBlock 100000000 768 13 = 541486 := wheelScaledBlock_step b12 h781
    have b14 : wheelScaledBlock 100000000 768 14 = 541486 := wheelScaledBlock_step b13 h782
    have b15 : wheelScaledBlock 100000000 768 15 = 541486 := wheelScaledBlock_step b14 h783
    have b16 : wheelScaledBlock 100000000 768 16 = 541486 := wheelScaledBlock_step b15 h784
    have b17 : wheelScaledBlock 100000000 768 17 = 541486 := wheelScaledBlock_step b16 h785
    have b18 : wheelScaledBlock 100000000 768 18 = 541486 := wheelScaledBlock_step b17 h786
    have b19 : wheelScaledBlock 100000000 768 19 = 668712 := wheelScaledBlock_step b18 h787
    have b20 : wheelScaledBlock 100000000 768 20 = 668712 := wheelScaledBlock_step b19 h788
    have b21 : wheelScaledBlock 100000000 768 21 = 668712 := wheelScaledBlock_step b20 h789
    have b22 : wheelScaledBlock 100000000 768 22 = 668712 := wheelScaledBlock_step b21 h790
    have b23 : wheelScaledBlock 100000000 768 23 = 668712 := wheelScaledBlock_step b22 h791
    have b24 : wheelScaledBlock 100000000 768 24 = 668712 := wheelScaledBlock_step b23 h792
    have b25 : wheelScaledBlock 100000000 768 25 = 807600 := wheelScaledBlock_step b24 h793
    have b26 : wheelScaledBlock 100000000 768 26 = 807600 := wheelScaledBlock_step b25 h794
    have b27 : wheelScaledBlock 100000000 768 27 = 807600 := wheelScaledBlock_step b26 h795
    have b28 : wheelScaledBlock 100000000 768 28 = 807600 := wheelScaledBlock_step b27 h796
    have b29 : wheelScaledBlock 100000000 768 29 = 933228 := wheelScaledBlock_step b28 h797
    have b30 : wheelScaledBlock 100000000 768 30 = 933228 := wheelScaledBlock_step b29 h798
    have b31 : wheelScaledBlock 100000000 768 31 = 1069097 := wheelScaledBlock_step b30 h799
    have b32 : wheelScaledBlock 100000000 768 32 = 1069097 := wheelScaledBlock_step b31 h800
    have b33 : wheelScaledBlock 100000000 768 33 = 1069097 := wheelScaledBlock_step b32 h801
    have b34 : wheelScaledBlock 100000000 768 34 = 1069097 := wheelScaledBlock_step b33 h802
    have b35 : wheelScaledBlock 100000000 768 35 = 1207985 := wheelScaledBlock_step b34 h803
    have b36 : wheelScaledBlock 100000000 768 36 = 1207985 := wheelScaledBlock_step b35 h804
    have b37 : wheelScaledBlock 100000000 768 37 = 1207985 := wheelScaledBlock_step b36 h805
    have b38 : wheelScaledBlock 100000000 768 38 = 1207985 := wheelScaledBlock_step b37 h806
    have b39 : wheelScaledBlock 100000000 768 39 = 1207985 := wheelScaledBlock_step b38 h807
    have b40 : wheelScaledBlock 100000000 768 40 = 1207985 := wheelScaledBlock_step b39 h808
    have b41 : wheelScaledBlock 100000000 768 41 = 1331747 := wheelScaledBlock_step b40 h809
    have b42 : wheelScaledBlock 100000000 768 42 = 1331747 := wheelScaledBlock_step b41 h810
    have b43 : wheelScaledBlock 100000000 768 43 = 1455203 := wheelScaledBlock_step b42 h811
    have b44 : wheelScaledBlock 100000000 768 44 = 1455203 := wheelScaledBlock_step b43 h812
    have b45 : wheelScaledBlock 100000000 768 45 = 1455203 := wheelScaledBlock_step b44 h813
    have b46 : wheelScaledBlock 100000000 768 46 = 1455203 := wheelScaledBlock_step b45 h814
    have b47 : wheelScaledBlock 100000000 768 47 = 1455203 := wheelScaledBlock_step b46 h815
    have b48 : wheelScaledBlock 100000000 768 48 = 1455203 := wheelScaledBlock_step b47 h816
    have b49 : wheelScaledBlock 100000000 768 49 = 1587478 := wheelScaledBlock_step b48 h817
    have b50 : wheelScaledBlock 100000000 768 50 = 1587478 := wheelScaledBlock_step b49 h818
    have b51 : wheelScaledBlock 100000000 768 51 = 1587478 := wheelScaledBlock_step b50 h819
    have b52 : wheelScaledBlock 100000000 768 52 = 1587478 := wheelScaledBlock_step b51 h820
    have b53 : wheelScaledBlock 100000000 768 53 = 1709429 := wheelScaledBlock_step b52 h821
    have b54 : wheelScaledBlock 100000000 768 54 = 1709429 := wheelScaledBlock_step b53 h822
    have b55 : wheelScaledBlock 100000000 768 55 = 1831083 := wheelScaledBlock_step b54 h823
    have b56 : wheelScaledBlock 100000000 768 56 = 1831083 := wheelScaledBlock_step b55 h824
    have b57 : wheelScaledBlock 100000000 768 57 = 1831083 := wheelScaledBlock_step b56 h825
    have b58 : wheelScaledBlock 100000000 768 58 = 1831083 := wheelScaledBlock_step b57 h826
    have b59 : wheelScaledBlock 100000000 768 59 = 1952148 := wheelScaledBlock_step b58 h827
    have b60 : wheelScaledBlock 100000000 768 60 = 1952148 := wheelScaledBlock_step b59 h828
    have b61 : wheelScaledBlock 100000000 768 61 = 2072920 := wheelScaledBlock_step b60 h829
    have b62 : wheelScaledBlock 100000000 768 62 = 2072920 := wheelScaledBlock_step b61 h830
    have b63 : wheelScaledBlock 100000000 768 63 = 2072920 := wheelScaledBlock_step b62 h831
    have b64 : wheelScaledBlock 100000000 768 64 = 2072920 := wheelScaledBlock_step b63 h832
    exact b64
  ·
    have h833 : wheelScaledTerm 100000000 833 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h834 : wheelScaledTerm 100000000 834 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h835 : wheelScaledTerm 100000000 835 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h836 : wheelScaledTerm 100000000 836 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h837 : wheelScaledTerm 100000000 837 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h838 : wheelScaledTerm 100000000 838 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h839 : wheelScaledTerm 100000000 839 = 119331 := by
      rw [wheelScaledTerm_of_factors _ _ [839] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h840 : wheelScaledTerm 100000000 840 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h841 : wheelScaledTerm 100000000 841 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [29,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h842 : wheelScaledTerm 100000000 842 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h843 : wheelScaledTerm 100000000 843 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h844 : wheelScaledTerm 100000000 844 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h845 : wheelScaledTerm 100000000 845 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h846 : wheelScaledTerm 100000000 846 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h847 : wheelScaledTerm 100000000 847 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h848 : wheelScaledTerm 100000000 848 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h849 : wheelScaledTerm 100000000 849 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h850 : wheelScaledTerm 100000000 850 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h851 : wheelScaledTerm 100000000 851 = 126262 := by
      rw [wheelScaledTerm_of_factors _ _ [23,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h852 : wheelScaledTerm 100000000 852 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h853 : wheelScaledTerm 100000000 853 = 117370 := by
      rw [wheelScaledTerm_of_factors _ _ [853] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h854 : wheelScaledTerm 100000000 854 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 832 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 832 1 = 0 := wheelScaledBlock_step b0 h833
    have b2 : wheelScaledBlock 100000000 832 2 = 0 := wheelScaledBlock_step b1 h834
    have b3 : wheelScaledBlock 100000000 832 3 = 0 := wheelScaledBlock_step b2 h835
    have b4 : wheelScaledBlock 100000000 832 4 = 0 := wheelScaledBlock_step b3 h836
    have b5 : wheelScaledBlock 100000000 832 5 = 0 := wheelScaledBlock_step b4 h837
    have b6 : wheelScaledBlock 100000000 832 6 = 0 := wheelScaledBlock_step b5 h838
    have b7 : wheelScaledBlock 100000000 832 7 = 119331 := wheelScaledBlock_step b6 h839
    have b8 : wheelScaledBlock 100000000 832 8 = 119331 := wheelScaledBlock_step b7 h840
    have b9 : wheelScaledBlock 100000000 832 9 = 119331 := wheelScaledBlock_step b8 h841
    have b10 : wheelScaledBlock 100000000 832 10 = 119331 := wheelScaledBlock_step b9 h842
    have b11 : wheelScaledBlock 100000000 832 11 = 119331 := wheelScaledBlock_step b10 h843
    have b12 : wheelScaledBlock 100000000 832 12 = 119331 := wheelScaledBlock_step b11 h844
    have b13 : wheelScaledBlock 100000000 832 13 = 119331 := wheelScaledBlock_step b12 h845
    have b14 : wheelScaledBlock 100000000 832 14 = 119331 := wheelScaledBlock_step b13 h846
    have b15 : wheelScaledBlock 100000000 832 15 = 119331 := wheelScaledBlock_step b14 h847
    have b16 : wheelScaledBlock 100000000 832 16 = 119331 := wheelScaledBlock_step b15 h848
    have b17 : wheelScaledBlock 100000000 832 17 = 119331 := wheelScaledBlock_step b16 h849
    have b18 : wheelScaledBlock 100000000 832 18 = 119331 := wheelScaledBlock_step b17 h850
    have b19 : wheelScaledBlock 100000000 832 19 = 245593 := wheelScaledBlock_step b18 h851
    have b20 : wheelScaledBlock 100000000 832 20 = 245593 := wheelScaledBlock_step b19 h852
    have b21 : wheelScaledBlock 100000000 832 21 = 362963 := wheelScaledBlock_step b20 h853
    have b22 : wheelScaledBlock 100000000 832 22 = 362963 := wheelScaledBlock_step b21 h854
    exact b22

end Subcubic.Wheel210.Finite
