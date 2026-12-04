import Subcubic.SelbergPrefixPart05

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_07 :
    selbergScaledBlock 100000000 736 12 = 822185 ∧
    selbergScaledBlock 100000000 748 20 = 1446354 ∧
    selbergScaledBlock 100000000 768 32 = 2236178 ∧
    selbergScaledBlock 100000000 800 32 = 1900447 ∧
    selbergScaledBlock 100000000 832 32 = 1427154 ∧
    selbergScaledBlock 100000000 864 18 = 798838 ∧
    selbergScaledBlock 100000000 882 14 = 835257 ∧
    selbergScaledBlock 100000000 896 32 = 1836063 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h737 : selbergScaledTerm 100000000 737 = 151515 := by
      rw [selbergScaledTerm_of_factors _ _ [11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h738 : selbergScaledTerm 100000000 738 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h739 : selbergScaledTerm 100000000 739 = 135501 := by
      rw [selbergScaledTerm_of_factors _ _ [739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h740 : selbergScaledTerm 100000000 740 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h741 : selbergScaledTerm 100000000 741 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h742 : selbergScaledTerm 100000000 742 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h743 : selbergScaledTerm 100000000 743 = 134770 := by
      rw [selbergScaledTerm_of_factors _ _ [743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h744 : selbergScaledTerm 100000000 744 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h745 : selbergScaledTerm 100000000 745 = 168918 := by
      rw [selbergScaledTerm_of_factors _ _ [5,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h746 : selbergScaledTerm 100000000 746 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h747 : selbergScaledTerm 100000000 747 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h748 : selbergScaledTerm 100000000 748 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 736 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 736 1 = 151515 := selbergScaledBlock_step b0 h737
    have b2 : selbergScaledBlock 100000000 736 2 = 151515 := selbergScaledBlock_step b1 h738
    have b3 : selbergScaledBlock 100000000 736 3 = 287016 := selbergScaledBlock_step b2 h739
    have b4 : selbergScaledBlock 100000000 736 4 = 287016 := selbergScaledBlock_step b3 h740
    have b5 : selbergScaledBlock 100000000 736 5 = 518497 := selbergScaledBlock_step b4 h741
    have b6 : selbergScaledBlock 100000000 736 6 = 518497 := selbergScaledBlock_step b5 h742
    have b7 : selbergScaledBlock 100000000 736 7 = 653267 := selbergScaledBlock_step b6 h743
    have b8 : selbergScaledBlock 100000000 736 8 = 653267 := selbergScaledBlock_step b7 h744
    have b9 : selbergScaledBlock 100000000 736 9 = 822185 := selbergScaledBlock_step b8 h745
    have b10 : selbergScaledBlock 100000000 736 10 = 822185 := selbergScaledBlock_step b9 h746
    have b11 : selbergScaledBlock 100000000 736 11 = 822185 := selbergScaledBlock_step b10 h747
    have b12 : selbergScaledBlock 100000000 736 12 = 822185 := selbergScaledBlock_step b11 h748
    exact b12
  ·
    have h749 : selbergScaledTerm 100000000 749 = 157232 := by
      rw [selbergScaledTerm_of_factors _ _ [7,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h750 : selbergScaledTerm 100000000 750 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h751 : selbergScaledTerm 100000000 751 = 133333 := by
      rw [selbergScaledTerm_of_factors _ _ [751] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h752 : selbergScaledTerm 100000000 752 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h753 : selbergScaledTerm 100000000 753 = 200000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h754 : selbergScaledTerm 100000000 754 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h755 : selbergScaledTerm 100000000 755 = 166666 := by
      rw [selbergScaledTerm_of_factors _ _ [5,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h756 : selbergScaledTerm 100000000 756 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h757 : selbergScaledTerm 100000000 757 = 132275 := by
      rw [selbergScaledTerm_of_factors _ _ [757] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h758 : selbergScaledTerm 100000000 758 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h759 : selbergScaledTerm 100000000 759 = 227272 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h760 : selbergScaledTerm 100000000 760 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h761 : selbergScaledTerm 100000000 761 = 131578 := by
      rw [selbergScaledTerm_of_factors _ _ [761] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h762 : selbergScaledTerm 100000000 762 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h763 : selbergScaledTerm 100000000 763 = 154320 := by
      rw [selbergScaledTerm_of_factors _ _ [7,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h764 : selbergScaledTerm 100000000 764 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h765 : selbergScaledTerm 100000000 765 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h766 : selbergScaledTerm 100000000 766 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h767 : selbergScaledTerm 100000000 767 = 143678 := by
      rw [selbergScaledTerm_of_factors _ _ [13,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h768 : selbergScaledTerm 100000000 768 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 748 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 748 1 = 157232 := selbergScaledBlock_step b0 h749
    have b2 : selbergScaledBlock 100000000 748 2 = 157232 := selbergScaledBlock_step b1 h750
    have b3 : selbergScaledBlock 100000000 748 3 = 290565 := selbergScaledBlock_step b2 h751
    have b4 : selbergScaledBlock 100000000 748 4 = 290565 := selbergScaledBlock_step b3 h752
    have b5 : selbergScaledBlock 100000000 748 5 = 490565 := selbergScaledBlock_step b4 h753
    have b6 : selbergScaledBlock 100000000 748 6 = 490565 := selbergScaledBlock_step b5 h754
    have b7 : selbergScaledBlock 100000000 748 7 = 657231 := selbergScaledBlock_step b6 h755
    have b8 : selbergScaledBlock 100000000 748 8 = 657231 := selbergScaledBlock_step b7 h756
    have b9 : selbergScaledBlock 100000000 748 9 = 789506 := selbergScaledBlock_step b8 h757
    have b10 : selbergScaledBlock 100000000 748 10 = 789506 := selbergScaledBlock_step b9 h758
    have b11 : selbergScaledBlock 100000000 748 11 = 1016778 := selbergScaledBlock_step b10 h759
    have b12 : selbergScaledBlock 100000000 748 12 = 1016778 := selbergScaledBlock_step b11 h760
    have b13 : selbergScaledBlock 100000000 748 13 = 1148356 := selbergScaledBlock_step b12 h761
    have b14 : selbergScaledBlock 100000000 748 14 = 1148356 := selbergScaledBlock_step b13 h762
    have b15 : selbergScaledBlock 100000000 748 15 = 1302676 := selbergScaledBlock_step b14 h763
    have b16 : selbergScaledBlock 100000000 748 16 = 1302676 := selbergScaledBlock_step b15 h764
    have b17 : selbergScaledBlock 100000000 748 17 = 1302676 := selbergScaledBlock_step b16 h765
    have b18 : selbergScaledBlock 100000000 748 18 = 1302676 := selbergScaledBlock_step b17 h766
    have b19 : selbergScaledBlock 100000000 748 19 = 1446354 := selbergScaledBlock_step b18 h767
    have b20 : selbergScaledBlock 100000000 748 20 = 1446354 := selbergScaledBlock_step b19 h768
    exact b20
  ·
    have h769 : selbergScaledTerm 100000000 769 = 130208 := by
      rw [selbergScaledTerm_of_factors _ _ [769] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h770 : selbergScaledTerm 100000000 770 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h771 : selbergScaledTerm 100000000 771 = 195312 := by
      rw [selbergScaledTerm_of_factors _ _ [3,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h772 : selbergScaledTerm 100000000 772 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h773 : selbergScaledTerm 100000000 773 = 129533 := by
      rw [selbergScaledTerm_of_factors _ _ [773] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h774 : selbergScaledTerm 100000000 774 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h775 : selbergScaledTerm 100000000 775 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h776 : selbergScaledTerm 100000000 776 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h777 : selbergScaledTerm 100000000 777 = 231481 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h778 : selbergScaledTerm 100000000 778 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h779 : selbergScaledTerm 100000000 779 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [19,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h780 : selbergScaledTerm 100000000 780 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h781 : selbergScaledTerm 100000000 781 = 142857 := by
      rw [selbergScaledTerm_of_factors _ _ [11,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h782 : selbergScaledTerm 100000000 782 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h783 : selbergScaledTerm 100000000 783 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h784 : selbergScaledTerm 100000000 784 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h785 : selbergScaledTerm 100000000 785 = 160256 := by
      rw [selbergScaledTerm_of_factors _ _ [5,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h786 : selbergScaledTerm 100000000 786 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h787 : selbergScaledTerm 100000000 787 = 127226 := by
      rw [selbergScaledTerm_of_factors _ _ [787] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h788 : selbergScaledTerm 100000000 788 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h789 : selbergScaledTerm 100000000 789 = 190839 := by
      rw [selbergScaledTerm_of_factors _ _ [3,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h790 : selbergScaledTerm 100000000 790 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h791 : selbergScaledTerm 100000000 791 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [7,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h792 : selbergScaledTerm 100000000 792 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h793 : selbergScaledTerm 100000000 793 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [13,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h794 : selbergScaledTerm 100000000 794 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h795 : selbergScaledTerm 100000000 795 = 240384 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h796 : selbergScaledTerm 100000000 796 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h797 : selbergScaledTerm 100000000 797 = 125628 := by
      rw [selbergScaledTerm_of_factors _ _ [797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h798 : selbergScaledTerm 100000000 798 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h799 : selbergScaledTerm 100000000 799 = 135869 := by
      rw [selbergScaledTerm_of_factors _ _ [17,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h800 : selbergScaledTerm 100000000 800 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 768 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 768 1 = 130208 := selbergScaledBlock_step b0 h769
    have b2 : selbergScaledBlock 100000000 768 2 = 130208 := selbergScaledBlock_step b1 h770
    have b3 : selbergScaledBlock 100000000 768 3 = 325520 := selbergScaledBlock_step b2 h771
    have b4 : selbergScaledBlock 100000000 768 4 = 325520 := selbergScaledBlock_step b3 h772
    have b5 : selbergScaledBlock 100000000 768 5 = 455053 := selbergScaledBlock_step b4 h773
    have b6 : selbergScaledBlock 100000000 768 6 = 455053 := selbergScaledBlock_step b5 h774
    have b7 : selbergScaledBlock 100000000 768 7 = 455053 := selbergScaledBlock_step b6 h775
    have b8 : selbergScaledBlock 100000000 768 8 = 455053 := selbergScaledBlock_step b7 h776
    have b9 : selbergScaledBlock 100000000 768 9 = 686534 := selbergScaledBlock_step b8 h777
    have b10 : selbergScaledBlock 100000000 768 10 = 686534 := selbergScaledBlock_step b9 h778
    have b11 : selbergScaledBlock 100000000 768 11 = 825422 := selbergScaledBlock_step b10 h779
    have b12 : selbergScaledBlock 100000000 768 12 = 825422 := selbergScaledBlock_step b11 h780
    have b13 : selbergScaledBlock 100000000 768 13 = 968279 := selbergScaledBlock_step b12 h781
    have b14 : selbergScaledBlock 100000000 768 14 = 968279 := selbergScaledBlock_step b13 h782
    have b15 : selbergScaledBlock 100000000 768 15 = 968279 := selbergScaledBlock_step b14 h783
    have b16 : selbergScaledBlock 100000000 768 16 = 968279 := selbergScaledBlock_step b15 h784
    have b17 : selbergScaledBlock 100000000 768 17 = 1128535 := selbergScaledBlock_step b16 h785
    have b18 : selbergScaledBlock 100000000 768 18 = 1128535 := selbergScaledBlock_step b17 h786
    have b19 : selbergScaledBlock 100000000 768 19 = 1255761 := selbergScaledBlock_step b18 h787
    have b20 : selbergScaledBlock 100000000 768 20 = 1255761 := selbergScaledBlock_step b19 h788
    have b21 : selbergScaledBlock 100000000 768 21 = 1446600 := selbergScaledBlock_step b20 h789
    have b22 : selbergScaledBlock 100000000 768 22 = 1446600 := selbergScaledBlock_step b21 h790
    have b23 : selbergScaledBlock 100000000 768 23 = 1595409 := selbergScaledBlock_step b22 h791
    have b24 : selbergScaledBlock 100000000 768 24 = 1595409 := selbergScaledBlock_step b23 h792
    have b25 : selbergScaledBlock 100000000 768 25 = 1734297 := selbergScaledBlock_step b24 h793
    have b26 : selbergScaledBlock 100000000 768 26 = 1734297 := selbergScaledBlock_step b25 h794
    have b27 : selbergScaledBlock 100000000 768 27 = 1974681 := selbergScaledBlock_step b26 h795
    have b28 : selbergScaledBlock 100000000 768 28 = 1974681 := selbergScaledBlock_step b27 h796
    have b29 : selbergScaledBlock 100000000 768 29 = 2100309 := selbergScaledBlock_step b28 h797
    have b30 : selbergScaledBlock 100000000 768 30 = 2100309 := selbergScaledBlock_step b29 h798
    have b31 : selbergScaledBlock 100000000 768 31 = 2236178 := selbergScaledBlock_step b30 h799
    have b32 : selbergScaledBlock 100000000 768 32 = 2236178 := selbergScaledBlock_step b31 h800
    exact b32
  ·
    have h801 : selbergScaledTerm 100000000 801 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h802 : selbergScaledTerm 100000000 802 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h803 : selbergScaledTerm 100000000 803 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [11,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h804 : selbergScaledTerm 100000000 804 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h805 : selbergScaledTerm 100000000 805 = 189393 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h806 : selbergScaledTerm 100000000 806 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h807 : selbergScaledTerm 100000000 807 = 186567 := by
      rw [selbergScaledTerm_of_factors _ _ [3,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h808 : selbergScaledTerm 100000000 808 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h809 : selbergScaledTerm 100000000 809 = 123762 := by
      rw [selbergScaledTerm_of_factors _ _ [809] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h810 : selbergScaledTerm 100000000 810 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h811 : selbergScaledTerm 100000000 811 = 123456 := by
      rw [selbergScaledTerm_of_factors _ _ [811] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h812 : selbergScaledTerm 100000000 812 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h813 : selbergScaledTerm 100000000 813 = 185185 := by
      rw [selbergScaledTerm_of_factors _ _ [3,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h814 : selbergScaledTerm 100000000 814 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h815 : selbergScaledTerm 100000000 815 = 154320 := by
      rw [selbergScaledTerm_of_factors _ _ [5,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h816 : selbergScaledTerm 100000000 816 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h817 : selbergScaledTerm 100000000 817 = 132275 := by
      rw [selbergScaledTerm_of_factors _ _ [19,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h818 : selbergScaledTerm 100000000 818 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h819 : selbergScaledTerm 100000000 819 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h820 : selbergScaledTerm 100000000 820 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h821 : selbergScaledTerm 100000000 821 = 121951 := by
      rw [selbergScaledTerm_of_factors _ _ [821] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h822 : selbergScaledTerm 100000000 822 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h823 : selbergScaledTerm 100000000 823 = 121654 := by
      rw [selbergScaledTerm_of_factors _ _ [823] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h824 : selbergScaledTerm 100000000 824 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h825 : selbergScaledTerm 100000000 825 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h826 : selbergScaledTerm 100000000 826 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h827 : selbergScaledTerm 100000000 827 = 121065 := by
      rw [selbergScaledTerm_of_factors _ _ [827] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h828 : selbergScaledTerm 100000000 828 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h829 : selbergScaledTerm 100000000 829 = 120772 := by
      rw [selbergScaledTerm_of_factors _ _ [829] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h830 : selbergScaledTerm 100000000 830 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h831 : selbergScaledTerm 100000000 831 = 181159 := by
      rw [selbergScaledTerm_of_factors _ _ [3,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h832 : selbergScaledTerm 100000000 832 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 800 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 800 1 = 0 := selbergScaledBlock_step b0 h801
    have b2 : selbergScaledBlock 100000000 800 2 = 0 := selbergScaledBlock_step b1 h802
    have b3 : selbergScaledBlock 100000000 800 3 = 138888 := selbergScaledBlock_step b2 h803
    have b4 : selbergScaledBlock 100000000 800 4 = 138888 := selbergScaledBlock_step b3 h804
    have b5 : selbergScaledBlock 100000000 800 5 = 328281 := selbergScaledBlock_step b4 h805
    have b6 : selbergScaledBlock 100000000 800 6 = 328281 := selbergScaledBlock_step b5 h806
    have b7 : selbergScaledBlock 100000000 800 7 = 514848 := selbergScaledBlock_step b6 h807
    have b8 : selbergScaledBlock 100000000 800 8 = 514848 := selbergScaledBlock_step b7 h808
    have b9 : selbergScaledBlock 100000000 800 9 = 638610 := selbergScaledBlock_step b8 h809
    have b10 : selbergScaledBlock 100000000 800 10 = 638610 := selbergScaledBlock_step b9 h810
    have b11 : selbergScaledBlock 100000000 800 11 = 762066 := selbergScaledBlock_step b10 h811
    have b12 : selbergScaledBlock 100000000 800 12 = 762066 := selbergScaledBlock_step b11 h812
    have b13 : selbergScaledBlock 100000000 800 13 = 947251 := selbergScaledBlock_step b12 h813
    have b14 : selbergScaledBlock 100000000 800 14 = 947251 := selbergScaledBlock_step b13 h814
    have b15 : selbergScaledBlock 100000000 800 15 = 1101571 := selbergScaledBlock_step b14 h815
    have b16 : selbergScaledBlock 100000000 800 16 = 1101571 := selbergScaledBlock_step b15 h816
    have b17 : selbergScaledBlock 100000000 800 17 = 1233846 := selbergScaledBlock_step b16 h817
    have b18 : selbergScaledBlock 100000000 800 18 = 1233846 := selbergScaledBlock_step b17 h818
    have b19 : selbergScaledBlock 100000000 800 19 = 1233846 := selbergScaledBlock_step b18 h819
    have b20 : selbergScaledBlock 100000000 800 20 = 1233846 := selbergScaledBlock_step b19 h820
    have b21 : selbergScaledBlock 100000000 800 21 = 1355797 := selbergScaledBlock_step b20 h821
    have b22 : selbergScaledBlock 100000000 800 22 = 1355797 := selbergScaledBlock_step b21 h822
    have b23 : selbergScaledBlock 100000000 800 23 = 1477451 := selbergScaledBlock_step b22 h823
    have b24 : selbergScaledBlock 100000000 800 24 = 1477451 := selbergScaledBlock_step b23 h824
    have b25 : selbergScaledBlock 100000000 800 25 = 1477451 := selbergScaledBlock_step b24 h825
    have b26 : selbergScaledBlock 100000000 800 26 = 1477451 := selbergScaledBlock_step b25 h826
    have b27 : selbergScaledBlock 100000000 800 27 = 1598516 := selbergScaledBlock_step b26 h827
    have b28 : selbergScaledBlock 100000000 800 28 = 1598516 := selbergScaledBlock_step b27 h828
    have b29 : selbergScaledBlock 100000000 800 29 = 1719288 := selbergScaledBlock_step b28 h829
    have b30 : selbergScaledBlock 100000000 800 30 = 1719288 := selbergScaledBlock_step b29 h830
    have b31 : selbergScaledBlock 100000000 800 31 = 1900447 := selbergScaledBlock_step b30 h831
    have b32 : selbergScaledBlock 100000000 800 32 = 1900447 := selbergScaledBlock_step b31 h832
    exact b32
  ·
    have h833 : selbergScaledTerm 100000000 833 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h834 : selbergScaledTerm 100000000 834 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h835 : selbergScaledTerm 100000000 835 = 150602 := by
      rw [selbergScaledTerm_of_factors _ _ [5,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h836 : selbergScaledTerm 100000000 836 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h837 : selbergScaledTerm 100000000 837 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h838 : selbergScaledTerm 100000000 838 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h839 : selbergScaledTerm 100000000 839 = 119331 := by
      rw [selbergScaledTerm_of_factors _ _ [839] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h840 : selbergScaledTerm 100000000 840 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h841 : selbergScaledTerm 100000000 841 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [29,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h842 : selbergScaledTerm 100000000 842 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h843 : selbergScaledTerm 100000000 843 = 178571 := by
      rw [selbergScaledTerm_of_factors _ _ [3,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h844 : selbergScaledTerm 100000000 844 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h845 : selbergScaledTerm 100000000 845 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h846 : selbergScaledTerm 100000000 846 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h847 : selbergScaledTerm 100000000 847 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h848 : selbergScaledTerm 100000000 848 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h849 : selbergScaledTerm 100000000 849 = 177304 := by
      rw [selbergScaledTerm_of_factors _ _ [3,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h850 : selbergScaledTerm 100000000 850 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h851 : selbergScaledTerm 100000000 851 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [23,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h852 : selbergScaledTerm 100000000 852 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h853 : selbergScaledTerm 100000000 853 = 117370 := by
      rw [selbergScaledTerm_of_factors _ _ [853] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h854 : selbergScaledTerm 100000000 854 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h855 : selbergScaledTerm 100000000 855 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h856 : selbergScaledTerm 100000000 856 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h857 : selbergScaledTerm 100000000 857 = 116822 := by
      rw [selbergScaledTerm_of_factors _ _ [857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h858 : selbergScaledTerm 100000000 858 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h859 : selbergScaledTerm 100000000 859 = 116550 := by
      rw [selbergScaledTerm_of_factors _ _ [859] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h860 : selbergScaledTerm 100000000 860 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h861 : selbergScaledTerm 100000000 861 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h862 : selbergScaledTerm 100000000 862 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h863 : selbergScaledTerm 100000000 863 = 116009 := by
      rw [selbergScaledTerm_of_factors _ _ [863] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h864 : selbergScaledTerm 100000000 864 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 832 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 832 1 = 0 := selbergScaledBlock_step b0 h833
    have b2 : selbergScaledBlock 100000000 832 2 = 0 := selbergScaledBlock_step b1 h834
    have b3 : selbergScaledBlock 100000000 832 3 = 150602 := selbergScaledBlock_step b2 h835
    have b4 : selbergScaledBlock 100000000 832 4 = 150602 := selbergScaledBlock_step b3 h836
    have b5 : selbergScaledBlock 100000000 832 5 = 150602 := selbergScaledBlock_step b4 h837
    have b6 : selbergScaledBlock 100000000 832 6 = 150602 := selbergScaledBlock_step b5 h838
    have b7 : selbergScaledBlock 100000000 832 7 = 269933 := selbergScaledBlock_step b6 h839
    have b8 : selbergScaledBlock 100000000 832 8 = 269933 := selbergScaledBlock_step b7 h840
    have b9 : selbergScaledBlock 100000000 832 9 = 269933 := selbergScaledBlock_step b8 h841
    have b10 : selbergScaledBlock 100000000 832 10 = 269933 := selbergScaledBlock_step b9 h842
    have b11 : selbergScaledBlock 100000000 832 11 = 448504 := selbergScaledBlock_step b10 h843
    have b12 : selbergScaledBlock 100000000 832 12 = 448504 := selbergScaledBlock_step b11 h844
    have b13 : selbergScaledBlock 100000000 832 13 = 448504 := selbergScaledBlock_step b12 h845
    have b14 : selbergScaledBlock 100000000 832 14 = 448504 := selbergScaledBlock_step b13 h846
    have b15 : selbergScaledBlock 100000000 832 15 = 448504 := selbergScaledBlock_step b14 h847
    have b16 : selbergScaledBlock 100000000 832 16 = 448504 := selbergScaledBlock_step b15 h848
    have b17 : selbergScaledBlock 100000000 832 17 = 625808 := selbergScaledBlock_step b16 h849
    have b18 : selbergScaledBlock 100000000 832 18 = 625808 := selbergScaledBlock_step b17 h850
    have b19 : selbergScaledBlock 100000000 832 19 = 752070 := selbergScaledBlock_step b18 h851
    have b20 : selbergScaledBlock 100000000 832 20 = 752070 := selbergScaledBlock_step b19 h852
    have b21 : selbergScaledBlock 100000000 832 21 = 869440 := selbergScaledBlock_step b20 h853
    have b22 : selbergScaledBlock 100000000 832 22 = 869440 := selbergScaledBlock_step b21 h854
    have b23 : selbergScaledBlock 100000000 832 23 = 869440 := selbergScaledBlock_step b22 h855
    have b24 : selbergScaledBlock 100000000 832 24 = 869440 := selbergScaledBlock_step b23 h856
    have b25 : selbergScaledBlock 100000000 832 25 = 986262 := selbergScaledBlock_step b24 h857
    have b26 : selbergScaledBlock 100000000 832 26 = 986262 := selbergScaledBlock_step b25 h858
    have b27 : selbergScaledBlock 100000000 832 27 = 1102812 := selbergScaledBlock_step b26 h859
    have b28 : selbergScaledBlock 100000000 832 28 = 1102812 := selbergScaledBlock_step b27 h860
    have b29 : selbergScaledBlock 100000000 832 29 = 1311145 := selbergScaledBlock_step b28 h861
    have b30 : selbergScaledBlock 100000000 832 30 = 1311145 := selbergScaledBlock_step b29 h862
    have b31 : selbergScaledBlock 100000000 832 31 = 1427154 := selbergScaledBlock_step b30 h863
    have b32 : selbergScaledBlock 100000000 832 32 = 1427154 := selbergScaledBlock_step b31 h864
    exact b32
  ·
    have h865 : selbergScaledTerm 100000000 865 = 145348 := by
      rw [selbergScaledTerm_of_factors _ _ [5,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h866 : selbergScaledTerm 100000000 866 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h867 : selbergScaledTerm 100000000 867 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h868 : selbergScaledTerm 100000000 868 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h869 : selbergScaledTerm 100000000 869 = 128205 := by
      rw [selbergScaledTerm_of_factors _ _ [11,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h870 : selbergScaledTerm 100000000 870 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h871 : selbergScaledTerm 100000000 871 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [13,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h872 : selbergScaledTerm 100000000 872 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h873 : selbergScaledTerm 100000000 873 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h874 : selbergScaledTerm 100000000 874 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h875 : selbergScaledTerm 100000000 875 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h876 : selbergScaledTerm 100000000 876 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h877 : selbergScaledTerm 100000000 877 = 114155 := by
      rw [selbergScaledTerm_of_factors _ _ [877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h878 : selbergScaledTerm 100000000 878 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h879 : selbergScaledTerm 100000000 879 = 171232 := by
      rw [selbergScaledTerm_of_factors _ _ [3,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h880 : selbergScaledTerm 100000000 880 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h881 : selbergScaledTerm 100000000 881 = 113636 := by
      rw [selbergScaledTerm_of_factors _ _ [881] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h882 : selbergScaledTerm 100000000 882 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 864 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 864 1 = 145348 := selbergScaledBlock_step b0 h865
    have b2 : selbergScaledBlock 100000000 864 2 = 145348 := selbergScaledBlock_step b1 h866
    have b3 : selbergScaledBlock 100000000 864 3 = 145348 := selbergScaledBlock_step b2 h867
    have b4 : selbergScaledBlock 100000000 864 4 = 145348 := selbergScaledBlock_step b3 h868
    have b5 : selbergScaledBlock 100000000 864 5 = 273553 := selbergScaledBlock_step b4 h869
    have b6 : selbergScaledBlock 100000000 864 6 = 273553 := selbergScaledBlock_step b5 h870
    have b7 : selbergScaledBlock 100000000 864 7 = 399815 := selbergScaledBlock_step b6 h871
    have b8 : selbergScaledBlock 100000000 864 8 = 399815 := selbergScaledBlock_step b7 h872
    have b9 : selbergScaledBlock 100000000 864 9 = 399815 := selbergScaledBlock_step b8 h873
    have b10 : selbergScaledBlock 100000000 864 10 = 399815 := selbergScaledBlock_step b9 h874
    have b11 : selbergScaledBlock 100000000 864 11 = 399815 := selbergScaledBlock_step b10 h875
    have b12 : selbergScaledBlock 100000000 864 12 = 399815 := selbergScaledBlock_step b11 h876
    have b13 : selbergScaledBlock 100000000 864 13 = 513970 := selbergScaledBlock_step b12 h877
    have b14 : selbergScaledBlock 100000000 864 14 = 513970 := selbergScaledBlock_step b13 h878
    have b15 : selbergScaledBlock 100000000 864 15 = 685202 := selbergScaledBlock_step b14 h879
    have b16 : selbergScaledBlock 100000000 864 16 = 685202 := selbergScaledBlock_step b15 h880
    have b17 : selbergScaledBlock 100000000 864 17 = 798838 := selbergScaledBlock_step b16 h881
    have b18 : selbergScaledBlock 100000000 864 18 = 798838 := selbergScaledBlock_step b17 h882
    exact b18
  ·
    have h883 : selbergScaledTerm 100000000 883 = 113378 := by
      rw [selbergScaledTerm_of_factors _ _ [883] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h884 : selbergScaledTerm 100000000 884 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h885 : selbergScaledTerm 100000000 885 = 215517 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h886 : selbergScaledTerm 100000000 886 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h887 : selbergScaledTerm 100000000 887 = 112866 := by
      rw [selbergScaledTerm_of_factors _ _ [887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h888 : selbergScaledTerm 100000000 888 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h889 : selbergScaledTerm 100000000 889 = 132275 := by
      rw [selbergScaledTerm_of_factors _ _ [7,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h890 : selbergScaledTerm 100000000 890 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h891 : selbergScaledTerm 100000000 891 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h892 : selbergScaledTerm 100000000 892 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h893 : selbergScaledTerm 100000000 893 = 120772 := by
      rw [selbergScaledTerm_of_factors _ _ [19,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h894 : selbergScaledTerm 100000000 894 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h895 : selbergScaledTerm 100000000 895 = 140449 := by
      rw [selbergScaledTerm_of_factors _ _ [5,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h896 : selbergScaledTerm 100000000 896 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 882 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 882 1 = 113378 := selbergScaledBlock_step b0 h883
    have b2 : selbergScaledBlock 100000000 882 2 = 113378 := selbergScaledBlock_step b1 h884
    have b3 : selbergScaledBlock 100000000 882 3 = 328895 := selbergScaledBlock_step b2 h885
    have b4 : selbergScaledBlock 100000000 882 4 = 328895 := selbergScaledBlock_step b3 h886
    have b5 : selbergScaledBlock 100000000 882 5 = 441761 := selbergScaledBlock_step b4 h887
    have b6 : selbergScaledBlock 100000000 882 6 = 441761 := selbergScaledBlock_step b5 h888
    have b7 : selbergScaledBlock 100000000 882 7 = 574036 := selbergScaledBlock_step b6 h889
    have b8 : selbergScaledBlock 100000000 882 8 = 574036 := selbergScaledBlock_step b7 h890
    have b9 : selbergScaledBlock 100000000 882 9 = 574036 := selbergScaledBlock_step b8 h891
    have b10 : selbergScaledBlock 100000000 882 10 = 574036 := selbergScaledBlock_step b9 h892
    have b11 : selbergScaledBlock 100000000 882 11 = 694808 := selbergScaledBlock_step b10 h893
    have b12 : selbergScaledBlock 100000000 882 12 = 694808 := selbergScaledBlock_step b11 h894
    have b13 : selbergScaledBlock 100000000 882 13 = 835257 := selbergScaledBlock_step b12 h895
    have b14 : selbergScaledBlock 100000000 882 14 = 835257 := selbergScaledBlock_step b13 h896
    exact b14
  ·
    have h897 : selbergScaledTerm 100000000 897 = 189393 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h898 : selbergScaledTerm 100000000 898 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h899 : selbergScaledTerm 100000000 899 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [29,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h900 : selbergScaledTerm 100000000 900 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h901 : selbergScaledTerm 100000000 901 = 120192 := by
      rw [selbergScaledTerm_of_factors _ _ [17,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h902 : selbergScaledTerm 100000000 902 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h903 : selbergScaledTerm 100000000 903 = 198412 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h904 : selbergScaledTerm 100000000 904 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h905 : selbergScaledTerm 100000000 905 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [5,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h906 : selbergScaledTerm 100000000 906 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h907 : selbergScaledTerm 100000000 907 = 110375 := by
      rw [selbergScaledTerm_of_factors _ _ [907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h908 : selbergScaledTerm 100000000 908 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h909 : selbergScaledTerm 100000000 909 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h910 : selbergScaledTerm 100000000 910 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h911 : selbergScaledTerm 100000000 911 = 109890 := by
      rw [selbergScaledTerm_of_factors _ _ [911] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h912 : selbergScaledTerm 100000000 912 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h913 : selbergScaledTerm 100000000 913 = 121951 := by
      rw [selbergScaledTerm_of_factors _ _ [11,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h914 : selbergScaledTerm 100000000 914 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h915 : selbergScaledTerm 100000000 915 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h916 : selbergScaledTerm 100000000 916 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h917 : selbergScaledTerm 100000000 917 = 128205 := by
      rw [selbergScaledTerm_of_factors _ _ [7,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h918 : selbergScaledTerm 100000000 918 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h919 : selbergScaledTerm 100000000 919 = 108932 := by
      rw [selbergScaledTerm_of_factors _ _ [919] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h920 : selbergScaledTerm 100000000 920 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h921 : selbergScaledTerm 100000000 921 = 163398 := by
      rw [selbergScaledTerm_of_factors _ _ [3,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h922 : selbergScaledTerm 100000000 922 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h923 : selbergScaledTerm 100000000 923 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [13,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h924 : selbergScaledTerm 100000000 924 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h925 : selbergScaledTerm 100000000 925 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h926 : selbergScaledTerm 100000000 926 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h927 : selbergScaledTerm 100000000 927 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h928 : selbergScaledTerm 100000000 928 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 896 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 896 1 = 189393 := selbergScaledBlock_step b0 h897
    have b2 : selbergScaledBlock 100000000 896 2 = 189393 := selbergScaledBlock_step b1 h898
    have b3 : selbergScaledBlock 100000000 896 3 = 308440 := selbergScaledBlock_step b2 h899
    have b4 : selbergScaledBlock 100000000 896 4 = 308440 := selbergScaledBlock_step b3 h900
    have b5 : selbergScaledBlock 100000000 896 5 = 428632 := selbergScaledBlock_step b4 h901
    have b6 : selbergScaledBlock 100000000 896 6 = 428632 := selbergScaledBlock_step b5 h902
    have b7 : selbergScaledBlock 100000000 896 7 = 627044 := selbergScaledBlock_step b6 h903
    have b8 : selbergScaledBlock 100000000 896 8 = 627044 := selbergScaledBlock_step b7 h904
    have b9 : selbergScaledBlock 100000000 896 9 = 765932 := selbergScaledBlock_step b8 h905
    have b10 : selbergScaledBlock 100000000 896 10 = 765932 := selbergScaledBlock_step b9 h906
    have b11 : selbergScaledBlock 100000000 896 11 = 876307 := selbergScaledBlock_step b10 h907
    have b12 : selbergScaledBlock 100000000 896 12 = 876307 := selbergScaledBlock_step b11 h908
    have b13 : selbergScaledBlock 100000000 896 13 = 876307 := selbergScaledBlock_step b12 h909
    have b14 : selbergScaledBlock 100000000 896 14 = 876307 := selbergScaledBlock_step b13 h910
    have b15 : selbergScaledBlock 100000000 896 15 = 986197 := selbergScaledBlock_step b14 h911
    have b16 : selbergScaledBlock 100000000 896 16 = 986197 := selbergScaledBlock_step b15 h912
    have b17 : selbergScaledBlock 100000000 896 17 = 1108148 := selbergScaledBlock_step b16 h913
    have b18 : selbergScaledBlock 100000000 896 18 = 1108148 := selbergScaledBlock_step b17 h914
    have b19 : selbergScaledBlock 100000000 896 19 = 1316481 := selbergScaledBlock_step b18 h915
    have b20 : selbergScaledBlock 100000000 896 20 = 1316481 := selbergScaledBlock_step b19 h916
    have b21 : selbergScaledBlock 100000000 896 21 = 1444686 := selbergScaledBlock_step b20 h917
    have b22 : selbergScaledBlock 100000000 896 22 = 1444686 := selbergScaledBlock_step b21 h918
    have b23 : selbergScaledBlock 100000000 896 23 = 1553618 := selbergScaledBlock_step b22 h919
    have b24 : selbergScaledBlock 100000000 896 24 = 1553618 := selbergScaledBlock_step b23 h920
    have b25 : selbergScaledBlock 100000000 896 25 = 1717016 := selbergScaledBlock_step b24 h921
    have b26 : selbergScaledBlock 100000000 896 26 = 1717016 := selbergScaledBlock_step b25 h922
    have b27 : selbergScaledBlock 100000000 896 27 = 1836063 := selbergScaledBlock_step b26 h923
    have b28 : selbergScaledBlock 100000000 896 28 = 1836063 := selbergScaledBlock_step b27 h924
    have b29 : selbergScaledBlock 100000000 896 29 = 1836063 := selbergScaledBlock_step b28 h925
    have b30 : selbergScaledBlock 100000000 896 30 = 1836063 := selbergScaledBlock_step b29 h926
    have b31 : selbergScaledBlock 100000000 896 31 = 1836063 := selbergScaledBlock_step b30 h927
    have b32 : selbergScaledBlock 100000000 896 32 = 1836063 := selbergScaledBlock_step b31 h928
    exact b32

end Subcubic.SelbergFinite
