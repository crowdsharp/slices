import Subcubic.SelbergPrefixPart14

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_16 :
    selbergScaledBlock 100000000 2784 32 = 582217 ∧
    selbergScaledBlock 100000000 2816 32 = 566534 ∧
    selbergScaledBlock 100000000 2848 32 = 523668 ∧
    selbergScaledBlock 100000000 2880 32 = 496596 ∧
    selbergScaledBlock 100000000 2912 32 = 596832 ∧
    selbergScaledBlock 100000000 2944 32 = 590527 ∧
    selbergScaledBlock 100000000 2976 32 = 546591 ∧
    selbergScaledBlock 100000000 3008 32 = 528168 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2785 : selbergScaledTerm 100000000 2785 = 44964 := by
      rw [selbergScaledTerm_of_factors _ _ [5,557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2786 : selbergScaledTerm 100000000 2786 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2787 : selbergScaledTerm 100000000 2787 = 53879 := by
      rw [selbergScaledTerm_of_factors _ _ [3,929] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2788 : selbergScaledTerm 100000000 2788 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2789 : selbergScaledTerm 100000000 2789 = 35868 := by
      rw [selbergScaledTerm_of_factors _ _ [2789] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2790 : selbergScaledTerm 100000000 2790 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2791 : selbergScaledTerm 100000000 2791 = 35842 := by
      rw [selbergScaledTerm_of_factors _ _ [2791] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2792 : selbergScaledTerm 100000000 2792 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2793 : selbergScaledTerm 100000000 2793 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2794 : selbergScaledTerm 100000000 2794 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2795 : selbergScaledTerm 100000000 2795 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2796 : selbergScaledTerm 100000000 2796 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2797 : selbergScaledTerm 100000000 2797 = 35765 := by
      rw [selbergScaledTerm_of_factors _ _ [2797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2798 : selbergScaledTerm 100000000 2798 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2799 : selbergScaledTerm 100000000 2799 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2800 : selbergScaledTerm 100000000 2800 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2801 : selbergScaledTerm 100000000 2801 = 35714 := by
      rw [selbergScaledTerm_of_factors _ _ [2801] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2802 : selbergScaledTerm 100000000 2802 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2803 : selbergScaledTerm 100000000 2803 = 35688 := by
      rw [selbergScaledTerm_of_factors _ _ [2803] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2804 : selbergScaledTerm 100000000 2804 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2805 : selbergScaledTerm 100000000 2805 = 78125 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2806 : selbergScaledTerm 100000000 2806 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2807 : selbergScaledTerm 100000000 2807 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2808 : selbergScaledTerm 100000000 2808 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2809 : selbergScaledTerm 100000000 2809 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [53,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2810 : selbergScaledTerm 100000000 2810 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2811 : selbergScaledTerm 100000000 2811 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [3,937] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2812 : selbergScaledTerm 100000000 2812 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2813 : selbergScaledTerm 100000000 2813 = 37202 := by
      rw [selbergScaledTerm_of_factors _ _ [29,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2814 : selbergScaledTerm 100000000 2814 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2815 : selbergScaledTerm 100000000 2815 = 44483 := by
      rw [selbergScaledTerm_of_factors _ _ [5,563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2816 : selbergScaledTerm 100000000 2816 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2784 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2784 1 = 44964 := selbergScaledBlock_step b0 h2785
    have b2 : selbergScaledBlock 100000000 2784 2 = 44964 := selbergScaledBlock_step b1 h2786
    have b3 : selbergScaledBlock 100000000 2784 3 = 98843 := selbergScaledBlock_step b2 h2787
    have b4 : selbergScaledBlock 100000000 2784 4 = 98843 := selbergScaledBlock_step b3 h2788
    have b5 : selbergScaledBlock 100000000 2784 5 = 134711 := selbergScaledBlock_step b4 h2789
    have b6 : selbergScaledBlock 100000000 2784 6 = 134711 := selbergScaledBlock_step b5 h2790
    have b7 : selbergScaledBlock 100000000 2784 7 = 170553 := selbergScaledBlock_step b6 h2791
    have b8 : selbergScaledBlock 100000000 2784 8 = 170553 := selbergScaledBlock_step b7 h2792
    have b9 : selbergScaledBlock 100000000 2784 9 = 170553 := selbergScaledBlock_step b8 h2793
    have b10 : selbergScaledBlock 100000000 2784 10 = 170553 := selbergScaledBlock_step b9 h2794
    have b11 : selbergScaledBlock 100000000 2784 11 = 220156 := selbergScaledBlock_step b10 h2795
    have b12 : selbergScaledBlock 100000000 2784 12 = 220156 := selbergScaledBlock_step b11 h2796
    have b13 : selbergScaledBlock 100000000 2784 13 = 255921 := selbergScaledBlock_step b12 h2797
    have b14 : selbergScaledBlock 100000000 2784 14 = 255921 := selbergScaledBlock_step b13 h2798
    have b15 : selbergScaledBlock 100000000 2784 15 = 255921 := selbergScaledBlock_step b14 h2799
    have b16 : selbergScaledBlock 100000000 2784 16 = 255921 := selbergScaledBlock_step b15 h2800
    have b17 : selbergScaledBlock 100000000 2784 17 = 291635 := selbergScaledBlock_step b16 h2801
    have b18 : selbergScaledBlock 100000000 2784 18 = 291635 := selbergScaledBlock_step b17 h2802
    have b19 : selbergScaledBlock 100000000 2784 19 = 327323 := selbergScaledBlock_step b18 h2803
    have b20 : selbergScaledBlock 100000000 2784 20 = 327323 := selbergScaledBlock_step b19 h2804
    have b21 : selbergScaledBlock 100000000 2784 21 = 405448 := selbergScaledBlock_step b20 h2805
    have b22 : selbergScaledBlock 100000000 2784 22 = 405448 := selbergScaledBlock_step b21 h2806
    have b23 : selbergScaledBlock 100000000 2784 23 = 447114 := selbergScaledBlock_step b22 h2807
    have b24 : selbergScaledBlock 100000000 2784 24 = 447114 := selbergScaledBlock_step b23 h2808
    have b25 : selbergScaledBlock 100000000 2784 25 = 447114 := selbergScaledBlock_step b24 h2809
    have b26 : selbergScaledBlock 100000000 2784 26 = 447114 := selbergScaledBlock_step b25 h2810
    have b27 : selbergScaledBlock 100000000 2784 27 = 500532 := selbergScaledBlock_step b26 h2811
    have b28 : selbergScaledBlock 100000000 2784 28 = 500532 := selbergScaledBlock_step b27 h2812
    have b29 : selbergScaledBlock 100000000 2784 29 = 537734 := selbergScaledBlock_step b28 h2813
    have b30 : selbergScaledBlock 100000000 2784 30 = 537734 := selbergScaledBlock_step b29 h2814
    have b31 : selbergScaledBlock 100000000 2784 31 = 582217 := selbergScaledBlock_step b30 h2815
    have b32 : selbergScaledBlock 100000000 2784 32 = 582217 := selbergScaledBlock_step b31 h2816
    exact b32
  ·
    have h2817 : selbergScaledTerm 100000000 2817 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2818 : selbergScaledTerm 100000000 2818 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2819 : selbergScaledTerm 100000000 2819 = 35486 := by
      rw [selbergScaledTerm_of_factors _ _ [2819] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2820 : selbergScaledTerm 100000000 2820 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2821 : selbergScaledTerm 100000000 2821 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2822 : selbergScaledTerm 100000000 2822 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2823 : selbergScaledTerm 100000000 2823 = 53191 := by
      rw [selbergScaledTerm_of_factors _ _ [3,941] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2824 : selbergScaledTerm 100000000 2824 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2825 : selbergScaledTerm 100000000 2825 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2826 : selbergScaledTerm 100000000 2826 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2827 : selbergScaledTerm 100000000 2827 = 39062 := by
      rw [selbergScaledTerm_of_factors _ _ [11,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2828 : selbergScaledTerm 100000000 2828 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2829 : selbergScaledTerm 100000000 2829 = 56818 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2830 : selbergScaledTerm 100000000 2830 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2831 : selbergScaledTerm 100000000 2831 = 37537 := by
      rw [selbergScaledTerm_of_factors _ _ [19,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2832 : selbergScaledTerm 100000000 2832 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2833 : selbergScaledTerm 100000000 2833 = 35310 := by
      rw [selbergScaledTerm_of_factors _ _ [2833] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2834 : selbergScaledTerm 100000000 2834 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2835 : selbergScaledTerm 100000000 2835 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2836 : selbergScaledTerm 100000000 2836 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2837 : selbergScaledTerm 100000000 2837 = 35260 := by
      rw [selbergScaledTerm_of_factors _ _ [2837] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2838 : selbergScaledTerm 100000000 2838 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2839 : selbergScaledTerm 100000000 2839 = 37650 := by
      rw [selbergScaledTerm_of_factors _ _ [17,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2840 : selbergScaledTerm 100000000 2840 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2841 : selbergScaledTerm 100000000 2841 = 52854 := by
      rw [selbergScaledTerm_of_factors _ _ [3,947] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2842 : selbergScaledTerm 100000000 2842 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2843 : selbergScaledTerm 100000000 2843 = 35186 := by
      rw [selbergScaledTerm_of_factors _ _ [2843] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2844 : selbergScaledTerm 100000000 2844 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2845 : selbergScaledTerm 100000000 2845 = 44014 := by
      rw [selbergScaledTerm_of_factors _ _ [5,569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2846 : selbergScaledTerm 100000000 2846 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2847 : selbergScaledTerm 100000000 2847 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2848 : selbergScaledTerm 100000000 2848 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2816 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2816 1 = 0 := selbergScaledBlock_step b0 h2817
    have b2 : selbergScaledBlock 100000000 2816 2 = 0 := selbergScaledBlock_step b1 h2818
    have b3 : selbergScaledBlock 100000000 2816 3 = 35486 := selbergScaledBlock_step b2 h2819
    have b4 : selbergScaledBlock 100000000 2816 4 = 35486 := selbergScaledBlock_step b3 h2820
    have b5 : selbergScaledBlock 100000000 2816 5 = 81782 := selbergScaledBlock_step b4 h2821
    have b6 : selbergScaledBlock 100000000 2816 6 = 81782 := selbergScaledBlock_step b5 h2822
    have b7 : selbergScaledBlock 100000000 2816 7 = 134973 := selbergScaledBlock_step b6 h2823
    have b8 : selbergScaledBlock 100000000 2816 8 = 134973 := selbergScaledBlock_step b7 h2824
    have b9 : selbergScaledBlock 100000000 2816 9 = 134973 := selbergScaledBlock_step b8 h2825
    have b10 : selbergScaledBlock 100000000 2816 10 = 134973 := selbergScaledBlock_step b9 h2826
    have b11 : selbergScaledBlock 100000000 2816 11 = 174035 := selbergScaledBlock_step b10 h2827
    have b12 : selbergScaledBlock 100000000 2816 12 = 174035 := selbergScaledBlock_step b11 h2828
    have b13 : selbergScaledBlock 100000000 2816 13 = 230853 := selbergScaledBlock_step b12 h2829
    have b14 : selbergScaledBlock 100000000 2816 14 = 230853 := selbergScaledBlock_step b13 h2830
    have b15 : selbergScaledBlock 100000000 2816 15 = 268390 := selbergScaledBlock_step b14 h2831
    have b16 : selbergScaledBlock 100000000 2816 16 = 268390 := selbergScaledBlock_step b15 h2832
    have b17 : selbergScaledBlock 100000000 2816 17 = 303700 := selbergScaledBlock_step b16 h2833
    have b18 : selbergScaledBlock 100000000 2816 18 = 303700 := selbergScaledBlock_step b17 h2834
    have b19 : selbergScaledBlock 100000000 2816 19 = 303700 := selbergScaledBlock_step b18 h2835
    have b20 : selbergScaledBlock 100000000 2816 20 = 303700 := selbergScaledBlock_step b19 h2836
    have b21 : selbergScaledBlock 100000000 2816 21 = 338960 := selbergScaledBlock_step b20 h2837
    have b22 : selbergScaledBlock 100000000 2816 22 = 338960 := selbergScaledBlock_step b21 h2838
    have b23 : selbergScaledBlock 100000000 2816 23 = 376610 := selbergScaledBlock_step b22 h2839
    have b24 : selbergScaledBlock 100000000 2816 24 = 376610 := selbergScaledBlock_step b23 h2840
    have b25 : selbergScaledBlock 100000000 2816 25 = 429464 := selbergScaledBlock_step b24 h2841
    have b26 : selbergScaledBlock 100000000 2816 26 = 429464 := selbergScaledBlock_step b25 h2842
    have b27 : selbergScaledBlock 100000000 2816 27 = 464650 := selbergScaledBlock_step b26 h2843
    have b28 : selbergScaledBlock 100000000 2816 28 = 464650 := selbergScaledBlock_step b27 h2844
    have b29 : selbergScaledBlock 100000000 2816 29 = 508664 := selbergScaledBlock_step b28 h2845
    have b30 : selbergScaledBlock 100000000 2816 30 = 508664 := selbergScaledBlock_step b29 h2846
    have b31 : selbergScaledBlock 100000000 2816 31 = 566534 := selbergScaledBlock_step b30 h2847
    have b32 : selbergScaledBlock 100000000 2816 32 = 566534 := selbergScaledBlock_step b31 h2848
    exact b32
  ·
    have h2849 : selbergScaledTerm 100000000 2849 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2850 : selbergScaledTerm 100000000 2850 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2851 : selbergScaledTerm 100000000 2851 = 35087 := by
      rw [selbergScaledTerm_of_factors _ _ [2851] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2852 : selbergScaledTerm 100000000 2852 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2853 : selbergScaledTerm 100000000 2853 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2854 : selbergScaledTerm 100000000 2854 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2855 : selbergScaledTerm 100000000 2855 = 43859 := by
      rw [selbergScaledTerm_of_factors _ _ [5,571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2856 : selbergScaledTerm 100000000 2856 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2857 : selbergScaledTerm 100000000 2857 = 35014 := by
      rw [selbergScaledTerm_of_factors _ _ [2857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2858 : selbergScaledTerm 100000000 2858 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2859 : selbergScaledTerm 100000000 2859 = 52521 := by
      rw [selbergScaledTerm_of_factors _ _ [3,953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2860 : selbergScaledTerm 100000000 2860 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2861 : selbergScaledTerm 100000000 2861 = 34965 := by
      rw [selbergScaledTerm_of_factors _ _ [2861] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2862 : selbergScaledTerm 100000000 2862 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2863 : selbergScaledTerm 100000000 2863 = 40849 := by
      rw [selbergScaledTerm_of_factors _ _ [7,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2864 : selbergScaledTerm 100000000 2864 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2865 : selbergScaledTerm 100000000 2865 = 65789 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2866 : selbergScaledTerm 100000000 2866 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2867 : selbergScaledTerm 100000000 2867 = 36231 := by
      rw [selbergScaledTerm_of_factors _ _ [47,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2868 : selbergScaledTerm 100000000 2868 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2869 : selbergScaledTerm 100000000 2869 = 37037 := by
      rw [selbergScaledTerm_of_factors _ _ [19,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2870 : selbergScaledTerm 100000000 2870 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2871 : selbergScaledTerm 100000000 2871 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2872 : selbergScaledTerm 100000000 2872 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2873 : selbergScaledTerm 100000000 2873 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [13,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2874 : selbergScaledTerm 100000000 2874 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2875 : selbergScaledTerm 100000000 2875 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2876 : selbergScaledTerm 100000000 2876 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2877 : selbergScaledTerm 100000000 2877 = 61274 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2878 : selbergScaledTerm 100000000 2878 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2879 : selbergScaledTerm 100000000 2879 = 34746 := by
      rw [selbergScaledTerm_of_factors _ _ [2879] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2880 : selbergScaledTerm 100000000 2880 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2848 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2848 1 = 46296 := selbergScaledBlock_step b0 h2849
    have b2 : selbergScaledBlock 100000000 2848 2 = 46296 := selbergScaledBlock_step b1 h2850
    have b3 : selbergScaledBlock 100000000 2848 3 = 81383 := selbergScaledBlock_step b2 h2851
    have b4 : selbergScaledBlock 100000000 2848 4 = 81383 := selbergScaledBlock_step b3 h2852
    have b5 : selbergScaledBlock 100000000 2848 5 = 81383 := selbergScaledBlock_step b4 h2853
    have b6 : selbergScaledBlock 100000000 2848 6 = 81383 := selbergScaledBlock_step b5 h2854
    have b7 : selbergScaledBlock 100000000 2848 7 = 125242 := selbergScaledBlock_step b6 h2855
    have b8 : selbergScaledBlock 100000000 2848 8 = 125242 := selbergScaledBlock_step b7 h2856
    have b9 : selbergScaledBlock 100000000 2848 9 = 160256 := selbergScaledBlock_step b8 h2857
    have b10 : selbergScaledBlock 100000000 2848 10 = 160256 := selbergScaledBlock_step b9 h2858
    have b11 : selbergScaledBlock 100000000 2848 11 = 212777 := selbergScaledBlock_step b10 h2859
    have b12 : selbergScaledBlock 100000000 2848 12 = 212777 := selbergScaledBlock_step b11 h2860
    have b13 : selbergScaledBlock 100000000 2848 13 = 247742 := selbergScaledBlock_step b12 h2861
    have b14 : selbergScaledBlock 100000000 2848 14 = 247742 := selbergScaledBlock_step b13 h2862
    have b15 : selbergScaledBlock 100000000 2848 15 = 288591 := selbergScaledBlock_step b14 h2863
    have b16 : selbergScaledBlock 100000000 2848 16 = 288591 := selbergScaledBlock_step b15 h2864
    have b17 : selbergScaledBlock 100000000 2848 17 = 354380 := selbergScaledBlock_step b16 h2865
    have b18 : selbergScaledBlock 100000000 2848 18 = 354380 := selbergScaledBlock_step b17 h2866
    have b19 : selbergScaledBlock 100000000 2848 19 = 390611 := selbergScaledBlock_step b18 h2867
    have b20 : selbergScaledBlock 100000000 2848 20 = 390611 := selbergScaledBlock_step b19 h2868
    have b21 : selbergScaledBlock 100000000 2848 21 = 427648 := selbergScaledBlock_step b20 h2869
    have b22 : selbergScaledBlock 100000000 2848 22 = 427648 := selbergScaledBlock_step b21 h2870
    have b23 : selbergScaledBlock 100000000 2848 23 = 427648 := selbergScaledBlock_step b22 h2871
    have b24 : selbergScaledBlock 100000000 2848 24 = 427648 := selbergScaledBlock_step b23 h2872
    have b25 : selbergScaledBlock 100000000 2848 25 = 427648 := selbergScaledBlock_step b24 h2873
    have b26 : selbergScaledBlock 100000000 2848 26 = 427648 := selbergScaledBlock_step b25 h2874
    have b27 : selbergScaledBlock 100000000 2848 27 = 427648 := selbergScaledBlock_step b26 h2875
    have b28 : selbergScaledBlock 100000000 2848 28 = 427648 := selbergScaledBlock_step b27 h2876
    have b29 : selbergScaledBlock 100000000 2848 29 = 488922 := selbergScaledBlock_step b28 h2877
    have b30 : selbergScaledBlock 100000000 2848 30 = 488922 := selbergScaledBlock_step b29 h2878
    have b31 : selbergScaledBlock 100000000 2848 31 = 523668 := selbergScaledBlock_step b30 h2879
    have b32 : selbergScaledBlock 100000000 2848 32 = 523668 := selbergScaledBlock_step b31 h2880
    exact b32
  ·
    have h2881 : selbergScaledTerm 100000000 2881 = 36075 := by
      rw [selbergScaledTerm_of_factors _ _ [43,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2882 : selbergScaledTerm 100000000 2882 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2883 : selbergScaledTerm 100000000 2883 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,31,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2884 : selbergScaledTerm 100000000 2884 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2885 : selbergScaledTerm 100000000 2885 = 43402 := by
      rw [selbergScaledTerm_of_factors _ _ [5,577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2886 : selbergScaledTerm 100000000 2886 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2887 : selbergScaledTerm 100000000 2887 = 34650 := by
      rw [selbergScaledTerm_of_factors _ _ [2887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2888 : selbergScaledTerm 100000000 2888 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2889 : selbergScaledTerm 100000000 2889 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2890 : selbergScaledTerm 100000000 2890 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2891 : selbergScaledTerm 100000000 2891 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2892 : selbergScaledTerm 100000000 2892 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2893 : selbergScaledTerm 100000000 2893 = 38167 := by
      rw [selbergScaledTerm_of_factors _ _ [11,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2894 : selbergScaledTerm 100000000 2894 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2895 : selbergScaledTerm 100000000 2895 = 65104 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2896 : selbergScaledTerm 100000000 2896 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2897 : selbergScaledTerm 100000000 2897 = 34530 := by
      rw [selbergScaledTerm_of_factors _ _ [2897] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2898 : selbergScaledTerm 100000000 2898 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2899 : selbergScaledTerm 100000000 2899 = 37537 := by
      rw [selbergScaledTerm_of_factors _ _ [13,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2900 : selbergScaledTerm 100000000 2900 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2901 : selbergScaledTerm 100000000 2901 = 51759 := by
      rw [selbergScaledTerm_of_factors _ _ [3,967] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2902 : selbergScaledTerm 100000000 2902 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2903 : selbergScaledTerm 100000000 2903 = 34458 := by
      rw [selbergScaledTerm_of_factors _ _ [2903] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2904 : selbergScaledTerm 100000000 2904 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2905 : selbergScaledTerm 100000000 2905 = 50813 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2906 : selbergScaledTerm 100000000 2906 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2907 : selbergScaledTerm 100000000 2907 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2908 : selbergScaledTerm 100000000 2908 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2909 : selbergScaledTerm 100000000 2909 = 34387 := by
      rw [selbergScaledTerm_of_factors _ _ [2909] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2910 : selbergScaledTerm 100000000 2910 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2911 : selbergScaledTerm 100000000 2911 = 35714 := by
      rw [selbergScaledTerm_of_factors _ _ [41,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2912 : selbergScaledTerm 100000000 2912 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2880 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2880 1 = 36075 := selbergScaledBlock_step b0 h2881
    have b2 : selbergScaledBlock 100000000 2880 2 = 36075 := selbergScaledBlock_step b1 h2882
    have b3 : selbergScaledBlock 100000000 2880 3 = 36075 := selbergScaledBlock_step b2 h2883
    have b4 : selbergScaledBlock 100000000 2880 4 = 36075 := selbergScaledBlock_step b3 h2884
    have b5 : selbergScaledBlock 100000000 2880 5 = 79477 := selbergScaledBlock_step b4 h2885
    have b6 : selbergScaledBlock 100000000 2880 6 = 79477 := selbergScaledBlock_step b5 h2886
    have b7 : selbergScaledBlock 100000000 2880 7 = 114127 := selbergScaledBlock_step b6 h2887
    have b8 : selbergScaledBlock 100000000 2880 8 = 114127 := selbergScaledBlock_step b7 h2888
    have b9 : selbergScaledBlock 100000000 2880 9 = 114127 := selbergScaledBlock_step b8 h2889
    have b10 : selbergScaledBlock 100000000 2880 10 = 114127 := selbergScaledBlock_step b9 h2890
    have b11 : selbergScaledBlock 100000000 2880 11 = 114127 := selbergScaledBlock_step b10 h2891
    have b12 : selbergScaledBlock 100000000 2880 12 = 114127 := selbergScaledBlock_step b11 h2892
    have b13 : selbergScaledBlock 100000000 2880 13 = 152294 := selbergScaledBlock_step b12 h2893
    have b14 : selbergScaledBlock 100000000 2880 14 = 152294 := selbergScaledBlock_step b13 h2894
    have b15 : selbergScaledBlock 100000000 2880 15 = 217398 := selbergScaledBlock_step b14 h2895
    have b16 : selbergScaledBlock 100000000 2880 16 = 217398 := selbergScaledBlock_step b15 h2896
    have b17 : selbergScaledBlock 100000000 2880 17 = 251928 := selbergScaledBlock_step b16 h2897
    have b18 : selbergScaledBlock 100000000 2880 18 = 251928 := selbergScaledBlock_step b17 h2898
    have b19 : selbergScaledBlock 100000000 2880 19 = 289465 := selbergScaledBlock_step b18 h2899
    have b20 : selbergScaledBlock 100000000 2880 20 = 289465 := selbergScaledBlock_step b19 h2900
    have b21 : selbergScaledBlock 100000000 2880 21 = 341224 := selbergScaledBlock_step b20 h2901
    have b22 : selbergScaledBlock 100000000 2880 22 = 341224 := selbergScaledBlock_step b21 h2902
    have b23 : selbergScaledBlock 100000000 2880 23 = 375682 := selbergScaledBlock_step b22 h2903
    have b24 : selbergScaledBlock 100000000 2880 24 = 375682 := selbergScaledBlock_step b23 h2904
    have b25 : selbergScaledBlock 100000000 2880 25 = 426495 := selbergScaledBlock_step b24 h2905
    have b26 : selbergScaledBlock 100000000 2880 26 = 426495 := selbergScaledBlock_step b25 h2906
    have b27 : selbergScaledBlock 100000000 2880 27 = 426495 := selbergScaledBlock_step b26 h2907
    have b28 : selbergScaledBlock 100000000 2880 28 = 426495 := selbergScaledBlock_step b27 h2908
    have b29 : selbergScaledBlock 100000000 2880 29 = 460882 := selbergScaledBlock_step b28 h2909
    have b30 : selbergScaledBlock 100000000 2880 30 = 460882 := selbergScaledBlock_step b29 h2910
    have b31 : selbergScaledBlock 100000000 2880 31 = 496596 := selbergScaledBlock_step b30 h2911
    have b32 : selbergScaledBlock 100000000 2880 32 = 496596 := selbergScaledBlock_step b31 h2912
    exact b32
  ·
    have h2913 : selbergScaledTerm 100000000 2913 = 51546 := by
      rw [selbergScaledTerm_of_factors _ _ [3,971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2914 : selbergScaledTerm 100000000 2914 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2915 : selbergScaledTerm 100000000 2915 = 48076 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2916 : selbergScaledTerm 100000000 2916 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2917 : selbergScaledTerm 100000000 2917 = 34293 := by
      rw [selbergScaledTerm_of_factors _ _ [2917] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2918 : selbergScaledTerm 100000000 2918 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2919 : selbergScaledTerm 100000000 2919 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2920 : selbergScaledTerm 100000000 2920 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2921 : selbergScaledTerm 100000000 2921 = 36075 := by
      rw [selbergScaledTerm_of_factors _ _ [23,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2922 : selbergScaledTerm 100000000 2922 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2923 : selbergScaledTerm 100000000 2923 = 35612 := by
      rw [selbergScaledTerm_of_factors _ _ [37,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2924 : selbergScaledTerm 100000000 2924 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2925 : selbergScaledTerm 100000000 2925 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2926 : selbergScaledTerm 100000000 2926 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2927 : selbergScaledTerm 100000000 2927 = 34176 := by
      rw [selbergScaledTerm_of_factors _ _ [2927] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2928 : selbergScaledTerm 100000000 2928 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2929 : selbergScaledTerm 100000000 2929 = 35714 := by
      rw [selbergScaledTerm_of_factors _ _ [29,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2930 : selbergScaledTerm 100000000 2930 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2931 : selbergScaledTerm 100000000 2931 = 51229 := by
      rw [selbergScaledTerm_of_factors _ _ [3,977] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2932 : selbergScaledTerm 100000000 2932 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2933 : selbergScaledTerm 100000000 2933 = 39872 := by
      rw [selbergScaledTerm_of_factors _ _ [7,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2934 : selbergScaledTerm 100000000 2934 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2935 : selbergScaledTerm 100000000 2935 = 42662 := by
      rw [selbergScaledTerm_of_factors _ _ [5,587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2936 : selbergScaledTerm 100000000 2936 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2937 : selbergScaledTerm 100000000 2937 = 56818 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2938 : selbergScaledTerm 100000000 2938 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2939 : selbergScaledTerm 100000000 2939 = 34036 := by
      rw [selbergScaledTerm_of_factors _ _ [2939] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2940 : selbergScaledTerm 100000000 2940 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2941 : selbergScaledTerm 100000000 2941 = 36337 := by
      rw [selbergScaledTerm_of_factors _ _ [17,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2942 : selbergScaledTerm 100000000 2942 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2943 : selbergScaledTerm 100000000 2943 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2944 : selbergScaledTerm 100000000 2944 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2912 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2912 1 = 51546 := selbergScaledBlock_step b0 h2913
    have b2 : selbergScaledBlock 100000000 2912 2 = 51546 := selbergScaledBlock_step b1 h2914
    have b3 : selbergScaledBlock 100000000 2912 3 = 99622 := selbergScaledBlock_step b2 h2915
    have b4 : selbergScaledBlock 100000000 2912 4 = 99622 := selbergScaledBlock_step b3 h2916
    have b5 : selbergScaledBlock 100000000 2912 5 = 133915 := selbergScaledBlock_step b4 h2917
    have b6 : selbergScaledBlock 100000000 2912 6 = 133915 := selbergScaledBlock_step b5 h2918
    have b7 : selbergScaledBlock 100000000 2912 7 = 194301 := selbergScaledBlock_step b6 h2919
    have b8 : selbergScaledBlock 100000000 2912 8 = 194301 := selbergScaledBlock_step b7 h2920
    have b9 : selbergScaledBlock 100000000 2912 9 = 230376 := selbergScaledBlock_step b8 h2921
    have b10 : selbergScaledBlock 100000000 2912 10 = 230376 := selbergScaledBlock_step b9 h2922
    have b11 : selbergScaledBlock 100000000 2912 11 = 265988 := selbergScaledBlock_step b10 h2923
    have b12 : selbergScaledBlock 100000000 2912 12 = 265988 := selbergScaledBlock_step b11 h2924
    have b13 : selbergScaledBlock 100000000 2912 13 = 265988 := selbergScaledBlock_step b12 h2925
    have b14 : selbergScaledBlock 100000000 2912 14 = 265988 := selbergScaledBlock_step b13 h2926
    have b15 : selbergScaledBlock 100000000 2912 15 = 300164 := selbergScaledBlock_step b14 h2927
    have b16 : selbergScaledBlock 100000000 2912 16 = 300164 := selbergScaledBlock_step b15 h2928
    have b17 : selbergScaledBlock 100000000 2912 17 = 335878 := selbergScaledBlock_step b16 h2929
    have b18 : selbergScaledBlock 100000000 2912 18 = 335878 := selbergScaledBlock_step b17 h2930
    have b19 : selbergScaledBlock 100000000 2912 19 = 387107 := selbergScaledBlock_step b18 h2931
    have b20 : selbergScaledBlock 100000000 2912 20 = 387107 := selbergScaledBlock_step b19 h2932
    have b21 : selbergScaledBlock 100000000 2912 21 = 426979 := selbergScaledBlock_step b20 h2933
    have b22 : selbergScaledBlock 100000000 2912 22 = 426979 := selbergScaledBlock_step b21 h2934
    have b23 : selbergScaledBlock 100000000 2912 23 = 469641 := selbergScaledBlock_step b22 h2935
    have b24 : selbergScaledBlock 100000000 2912 24 = 469641 := selbergScaledBlock_step b23 h2936
    have b25 : selbergScaledBlock 100000000 2912 25 = 526459 := selbergScaledBlock_step b24 h2937
    have b26 : selbergScaledBlock 100000000 2912 26 = 526459 := selbergScaledBlock_step b25 h2938
    have b27 : selbergScaledBlock 100000000 2912 27 = 560495 := selbergScaledBlock_step b26 h2939
    have b28 : selbergScaledBlock 100000000 2912 28 = 560495 := selbergScaledBlock_step b27 h2940
    have b29 : selbergScaledBlock 100000000 2912 29 = 596832 := selbergScaledBlock_step b28 h2941
    have b30 : selbergScaledBlock 100000000 2912 30 = 596832 := selbergScaledBlock_step b29 h2942
    have b31 : selbergScaledBlock 100000000 2912 31 = 596832 := selbergScaledBlock_step b30 h2943
    have b32 : selbergScaledBlock 100000000 2912 32 = 596832 := selbergScaledBlock_step b31 h2944
    exact b32
  ·
    have h2945 : selbergScaledTerm 100000000 2945 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [5,19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2946 : selbergScaledTerm 100000000 2946 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2947 : selbergScaledTerm 100000000 2947 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [7,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2948 : selbergScaledTerm 100000000 2948 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2949 : selbergScaledTerm 100000000 2949 = 50916 := by
      rw [selbergScaledTerm_of_factors _ _ [3,983] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2950 : selbergScaledTerm 100000000 2950 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2951 : selbergScaledTerm 100000000 2951 = 36873 := by
      rw [selbergScaledTerm_of_factors _ _ [13,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2952 : selbergScaledTerm 100000000 2952 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2953 : selbergScaledTerm 100000000 2953 = 33875 := by
      rw [selbergScaledTerm_of_factors _ _ [2953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2954 : selbergScaledTerm 100000000 2954 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2955 : selbergScaledTerm 100000000 2955 = 63775 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2956 : selbergScaledTerm 100000000 2956 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2957 : selbergScaledTerm 100000000 2957 = 33829 := by
      rw [selbergScaledTerm_of_factors _ _ [2957] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2958 : selbergScaledTerm 100000000 2958 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2959 : selbergScaledTerm 100000000 2959 = 37313 := by
      rw [selbergScaledTerm_of_factors _ _ [11,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2960 : selbergScaledTerm 100000000 2960 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2961 : selbergScaledTerm 100000000 2961 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2962 : selbergScaledTerm 100000000 2962 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2963 : selbergScaledTerm 100000000 2963 = 33760 := by
      rw [selbergScaledTerm_of_factors _ _ [2963] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2964 : selbergScaledTerm 100000000 2964 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2965 : selbergScaledTerm 100000000 2965 = 42229 := by
      rw [selbergScaledTerm_of_factors _ _ [5,593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2966 : selbergScaledTerm 100000000 2966 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2967 : selbergScaledTerm 100000000 2967 = 54112 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2968 : selbergScaledTerm 100000000 2968 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2969 : selbergScaledTerm 100000000 2969 = 33692 := by
      rw [selbergScaledTerm_of_factors _ _ [2969] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2970 : selbergScaledTerm 100000000 2970 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2971 : selbergScaledTerm 100000000 2971 = 33670 := by
      rw [selbergScaledTerm_of_factors _ _ [2971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2972 : selbergScaledTerm 100000000 2972 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2973 : selbergScaledTerm 100000000 2973 = 50505 := by
      rw [selbergScaledTerm_of_factors _ _ [3,991] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2974 : selbergScaledTerm 100000000 2974 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2975 : selbergScaledTerm 100000000 2975 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2976 : selbergScaledTerm 100000000 2976 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2944 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2944 1 = 46296 := selbergScaledBlock_step b0 h2945
    have b2 : selbergScaledBlock 100000000 2944 2 = 46296 := selbergScaledBlock_step b1 h2946
    have b3 : selbergScaledBlock 100000000 2944 3 = 85978 := selbergScaledBlock_step b2 h2947
    have b4 : selbergScaledBlock 100000000 2944 4 = 85978 := selbergScaledBlock_step b3 h2948
    have b5 : selbergScaledBlock 100000000 2944 5 = 136894 := selbergScaledBlock_step b4 h2949
    have b6 : selbergScaledBlock 100000000 2944 6 = 136894 := selbergScaledBlock_step b5 h2950
    have b7 : selbergScaledBlock 100000000 2944 7 = 173767 := selbergScaledBlock_step b6 h2951
    have b8 : selbergScaledBlock 100000000 2944 8 = 173767 := selbergScaledBlock_step b7 h2952
    have b9 : selbergScaledBlock 100000000 2944 9 = 207642 := selbergScaledBlock_step b8 h2953
    have b10 : selbergScaledBlock 100000000 2944 10 = 207642 := selbergScaledBlock_step b9 h2954
    have b11 : selbergScaledBlock 100000000 2944 11 = 271417 := selbergScaledBlock_step b10 h2955
    have b12 : selbergScaledBlock 100000000 2944 12 = 271417 := selbergScaledBlock_step b11 h2956
    have b13 : selbergScaledBlock 100000000 2944 13 = 305246 := selbergScaledBlock_step b12 h2957
    have b14 : selbergScaledBlock 100000000 2944 14 = 305246 := selbergScaledBlock_step b13 h2958
    have b15 : selbergScaledBlock 100000000 2944 15 = 342559 := selbergScaledBlock_step b14 h2959
    have b16 : selbergScaledBlock 100000000 2944 16 = 342559 := selbergScaledBlock_step b15 h2960
    have b17 : selbergScaledBlock 100000000 2944 17 = 342559 := selbergScaledBlock_step b16 h2961
    have b18 : selbergScaledBlock 100000000 2944 18 = 342559 := selbergScaledBlock_step b17 h2962
    have b19 : selbergScaledBlock 100000000 2944 19 = 376319 := selbergScaledBlock_step b18 h2963
    have b20 : selbergScaledBlock 100000000 2944 20 = 376319 := selbergScaledBlock_step b19 h2964
    have b21 : selbergScaledBlock 100000000 2944 21 = 418548 := selbergScaledBlock_step b20 h2965
    have b22 : selbergScaledBlock 100000000 2944 22 = 418548 := selbergScaledBlock_step b21 h2966
    have b23 : selbergScaledBlock 100000000 2944 23 = 472660 := selbergScaledBlock_step b22 h2967
    have b24 : selbergScaledBlock 100000000 2944 24 = 472660 := selbergScaledBlock_step b23 h2968
    have b25 : selbergScaledBlock 100000000 2944 25 = 506352 := selbergScaledBlock_step b24 h2969
    have b26 : selbergScaledBlock 100000000 2944 26 = 506352 := selbergScaledBlock_step b25 h2970
    have b27 : selbergScaledBlock 100000000 2944 27 = 540022 := selbergScaledBlock_step b26 h2971
    have b28 : selbergScaledBlock 100000000 2944 28 = 540022 := selbergScaledBlock_step b27 h2972
    have b29 : selbergScaledBlock 100000000 2944 29 = 590527 := selbergScaledBlock_step b28 h2973
    have b30 : selbergScaledBlock 100000000 2944 30 = 590527 := selbergScaledBlock_step b29 h2974
    have b31 : selbergScaledBlock 100000000 2944 31 = 590527 := selbergScaledBlock_step b30 h2975
    have b32 : selbergScaledBlock 100000000 2944 32 = 590527 := selbergScaledBlock_step b31 h2976
    exact b32
  ·
    have h2977 : selbergScaledTerm 100000000 2977 = 36549 := by
      rw [selbergScaledTerm_of_factors _ _ [13,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2978 : selbergScaledTerm 100000000 2978 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2979 : selbergScaledTerm 100000000 2979 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2980 : selbergScaledTerm 100000000 2980 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2981 : selbergScaledTerm 100000000 2981 = 37037 := by
      rw [selbergScaledTerm_of_factors _ _ [11,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2982 : selbergScaledTerm 100000000 2982 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2983 : selbergScaledTerm 100000000 2983 = 35612 := by
      rw [selbergScaledTerm_of_factors _ _ [19,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2984 : selbergScaledTerm 100000000 2984 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2985 : selbergScaledTerm 100000000 2985 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2986 : selbergScaledTerm 100000000 2986 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2987 : selbergScaledTerm 100000000 2987 = 35014 := by
      rw [selbergScaledTerm_of_factors _ _ [29,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2988 : selbergScaledTerm 100000000 2988 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2989 : selbergScaledTerm 100000000 2989 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2990 : selbergScaledTerm 100000000 2990 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2991 : selbergScaledTerm 100000000 2991 = 50200 := by
      rw [selbergScaledTerm_of_factors _ _ [3,997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2992 : selbergScaledTerm 100000000 2992 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2993 : selbergScaledTerm 100000000 2993 = 34722 := by
      rw [selbergScaledTerm_of_factors _ _ [41,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2994 : selbergScaledTerm 100000000 2994 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2995 : selbergScaledTerm 100000000 2995 = 41806 := by
      rw [selbergScaledTerm_of_factors _ _ [5,599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2996 : selbergScaledTerm 100000000 2996 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2997 : selbergScaledTerm 100000000 2997 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2998 : selbergScaledTerm 100000000 2998 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2999 : selbergScaledTerm 100000000 2999 = 33355 := by
      rw [selbergScaledTerm_of_factors _ _ [2999] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3000 : selbergScaledTerm 100000000 3000 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3001 : selbergScaledTerm 100000000 3001 = 33333 := by
      rw [selbergScaledTerm_of_factors _ _ [3001] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3002 : selbergScaledTerm 100000000 3002 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3003 : selbergScaledTerm 100000000 3003 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3004 : selbergScaledTerm 100000000 3004 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3005 : selbergScaledTerm 100000000 3005 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [5,601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3006 : selbergScaledTerm 100000000 3006 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3007 : selbergScaledTerm 100000000 3007 = 34722 := by
      rw [selbergScaledTerm_of_factors _ _ [31,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3008 : selbergScaledTerm 100000000 3008 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2976 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2976 1 = 36549 := selbergScaledBlock_step b0 h2977
    have b2 : selbergScaledBlock 100000000 2976 2 = 36549 := selbergScaledBlock_step b1 h2978
    have b3 : selbergScaledBlock 100000000 2976 3 = 36549 := selbergScaledBlock_step b2 h2979
    have b4 : selbergScaledBlock 100000000 2976 4 = 36549 := selbergScaledBlock_step b3 h2980
    have b5 : selbergScaledBlock 100000000 2976 5 = 73586 := selbergScaledBlock_step b4 h2981
    have b6 : selbergScaledBlock 100000000 2976 6 = 73586 := selbergScaledBlock_step b5 h2982
    have b7 : selbergScaledBlock 100000000 2976 7 = 109198 := selbergScaledBlock_step b6 h2983
    have b8 : selbergScaledBlock 100000000 2976 8 = 109198 := selbergScaledBlock_step b7 h2984
    have b9 : selbergScaledBlock 100000000 2976 9 = 172329 := selbergScaledBlock_step b8 h2985
    have b10 : selbergScaledBlock 100000000 2976 10 = 172329 := selbergScaledBlock_step b9 h2986
    have b11 : selbergScaledBlock 100000000 2976 11 = 207343 := selbergScaledBlock_step b10 h2987
    have b12 : selbergScaledBlock 100000000 2976 12 = 207343 := selbergScaledBlock_step b11 h2988
    have b13 : selbergScaledBlock 100000000 2976 13 = 207343 := selbergScaledBlock_step b12 h2989
    have b14 : selbergScaledBlock 100000000 2976 14 = 207343 := selbergScaledBlock_step b13 h2990
    have b15 : selbergScaledBlock 100000000 2976 15 = 257543 := selbergScaledBlock_step b14 h2991
    have b16 : selbergScaledBlock 100000000 2976 16 = 257543 := selbergScaledBlock_step b15 h2992
    have b17 : selbergScaledBlock 100000000 2976 17 = 292265 := selbergScaledBlock_step b16 h2993
    have b18 : selbergScaledBlock 100000000 2976 18 = 292265 := selbergScaledBlock_step b17 h2994
    have b19 : selbergScaledBlock 100000000 2976 19 = 334071 := selbergScaledBlock_step b18 h2995
    have b20 : selbergScaledBlock 100000000 2976 20 = 334071 := selbergScaledBlock_step b19 h2996
    have b21 : selbergScaledBlock 100000000 2976 21 = 334071 := selbergScaledBlock_step b20 h2997
    have b22 : selbergScaledBlock 100000000 2976 22 = 334071 := selbergScaledBlock_step b21 h2998
    have b23 : selbergScaledBlock 100000000 2976 23 = 367426 := selbergScaledBlock_step b22 h2999
    have b24 : selbergScaledBlock 100000000 2976 24 = 367426 := selbergScaledBlock_step b23 h3000
    have b25 : selbergScaledBlock 100000000 2976 25 = 400759 := selbergScaledBlock_step b24 h3001
    have b26 : selbergScaledBlock 100000000 2976 26 = 400759 := selbergScaledBlock_step b25 h3002
    have b27 : selbergScaledBlock 100000000 2976 27 = 470203 := selbergScaledBlock_step b26 h3003
    have b28 : selbergScaledBlock 100000000 2976 28 = 470203 := selbergScaledBlock_step b27 h3004
    have b29 : selbergScaledBlock 100000000 2976 29 = 511869 := selbergScaledBlock_step b28 h3005
    have b30 : selbergScaledBlock 100000000 2976 30 = 511869 := selbergScaledBlock_step b29 h3006
    have b31 : selbergScaledBlock 100000000 2976 31 = 546591 := selbergScaledBlock_step b30 h3007
    have b32 : selbergScaledBlock 100000000 2976 32 = 546591 := selbergScaledBlock_step b31 h3008
    exact b32
  ·
    have h3009 : selbergScaledTerm 100000000 3009 = 53879 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3010 : selbergScaledTerm 100000000 3010 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3011 : selbergScaledTerm 100000000 3011 = 33222 := by
      rw [selbergScaledTerm_of_factors _ _ [3011] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3012 : selbergScaledTerm 100000000 3012 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3013 : selbergScaledTerm 100000000 3013 = 34965 := by
      rw [selbergScaledTerm_of_factors _ _ [23,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3014 : selbergScaledTerm 100000000 3014 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3015 : selbergScaledTerm 100000000 3015 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3016 : selbergScaledTerm 100000000 3016 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3017 : selbergScaledTerm 100000000 3017 = 38759 := by
      rw [selbergScaledTerm_of_factors _ _ [7,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3018 : selbergScaledTerm 100000000 3018 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3019 : selbergScaledTerm 100000000 3019 = 33134 := by
      rw [selbergScaledTerm_of_factors _ _ [3019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3020 : selbergScaledTerm 100000000 3020 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3021 : selbergScaledTerm 100000000 3021 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3022 : selbergScaledTerm 100000000 3022 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3023 : selbergScaledTerm 100000000 3023 = 33090 := by
      rw [selbergScaledTerm_of_factors _ _ [3023] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3024 : selbergScaledTerm 100000000 3024 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3025 : selbergScaledTerm 100000000 3025 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3026 : selbergScaledTerm 100000000 3026 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3027 : selbergScaledTerm 100000000 3027 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1009] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3028 : selbergScaledTerm 100000000 3028 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3029 : selbergScaledTerm 100000000 3029 = 35919 := by
      rw [selbergScaledTerm_of_factors _ _ [13,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3030 : selbergScaledTerm 100000000 3030 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3031 : selbergScaledTerm 100000000 3031 = 38580 := by
      rw [selbergScaledTerm_of_factors _ _ [7,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3032 : selbergScaledTerm 100000000 3032 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3033 : selbergScaledTerm 100000000 3033 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3034 : selbergScaledTerm 100000000 3034 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3035 : selbergScaledTerm 100000000 3035 = 41254 := by
      rw [selbergScaledTerm_of_factors _ _ [5,607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3036 : selbergScaledTerm 100000000 3036 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3037 : selbergScaledTerm 100000000 3037 = 32938 := by
      rw [selbergScaledTerm_of_factors _ _ [3037] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3038 : selbergScaledTerm 100000000 3038 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3039 : selbergScaledTerm 100000000 3039 = 49407 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1013] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3040 : selbergScaledTerm 100000000 3040 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3008 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3008 1 = 53879 := selbergScaledBlock_step b0 h3009
    have b2 : selbergScaledBlock 100000000 3008 2 = 53879 := selbergScaledBlock_step b1 h3010
    have b3 : selbergScaledBlock 100000000 3008 3 = 87101 := selbergScaledBlock_step b2 h3011
    have b4 : selbergScaledBlock 100000000 3008 4 = 87101 := selbergScaledBlock_step b3 h3012
    have b5 : selbergScaledBlock 100000000 3008 5 = 122066 := selbergScaledBlock_step b4 h3013
    have b6 : selbergScaledBlock 100000000 3008 6 = 122066 := selbergScaledBlock_step b5 h3014
    have b7 : selbergScaledBlock 100000000 3008 7 = 122066 := selbergScaledBlock_step b6 h3015
    have b8 : selbergScaledBlock 100000000 3008 8 = 122066 := selbergScaledBlock_step b7 h3016
    have b9 : selbergScaledBlock 100000000 3008 9 = 160825 := selbergScaledBlock_step b8 h3017
    have b10 : selbergScaledBlock 100000000 3008 10 = 160825 := selbergScaledBlock_step b9 h3018
    have b11 : selbergScaledBlock 100000000 3008 11 = 193959 := selbergScaledBlock_step b10 h3019
    have b12 : selbergScaledBlock 100000000 3008 12 = 193959 := selbergScaledBlock_step b11 h3020
    have b13 : selbergScaledBlock 100000000 3008 13 = 247377 := selbergScaledBlock_step b12 h3021
    have b14 : selbergScaledBlock 100000000 3008 14 = 247377 := selbergScaledBlock_step b13 h3022
    have b15 : selbergScaledBlock 100000000 3008 15 = 280467 := selbergScaledBlock_step b14 h3023
    have b16 : selbergScaledBlock 100000000 3008 16 = 280467 := selbergScaledBlock_step b15 h3024
    have b17 : selbergScaledBlock 100000000 3008 17 = 280467 := selbergScaledBlock_step b16 h3025
    have b18 : selbergScaledBlock 100000000 3008 18 = 280467 := selbergScaledBlock_step b17 h3026
    have b19 : selbergScaledBlock 100000000 3008 19 = 330070 := selbergScaledBlock_step b18 h3027
    have b20 : selbergScaledBlock 100000000 3008 20 = 330070 := selbergScaledBlock_step b19 h3028
    have b21 : selbergScaledBlock 100000000 3008 21 = 365989 := selbergScaledBlock_step b20 h3029
    have b22 : selbergScaledBlock 100000000 3008 22 = 365989 := selbergScaledBlock_step b21 h3030
    have b23 : selbergScaledBlock 100000000 3008 23 = 404569 := selbergScaledBlock_step b22 h3031
    have b24 : selbergScaledBlock 100000000 3008 24 = 404569 := selbergScaledBlock_step b23 h3032
    have b25 : selbergScaledBlock 100000000 3008 25 = 404569 := selbergScaledBlock_step b24 h3033
    have b26 : selbergScaledBlock 100000000 3008 26 = 404569 := selbergScaledBlock_step b25 h3034
    have b27 : selbergScaledBlock 100000000 3008 27 = 445823 := selbergScaledBlock_step b26 h3035
    have b28 : selbergScaledBlock 100000000 3008 28 = 445823 := selbergScaledBlock_step b27 h3036
    have b29 : selbergScaledBlock 100000000 3008 29 = 478761 := selbergScaledBlock_step b28 h3037
    have b30 : selbergScaledBlock 100000000 3008 30 = 478761 := selbergScaledBlock_step b29 h3038
    have b31 : selbergScaledBlock 100000000 3008 31 = 528168 := selbergScaledBlock_step b30 h3039
    have b32 : selbergScaledBlock 100000000 3008 32 = 528168 := selbergScaledBlock_step b31 h3040
    exact b32

end Subcubic.SelbergFinite
