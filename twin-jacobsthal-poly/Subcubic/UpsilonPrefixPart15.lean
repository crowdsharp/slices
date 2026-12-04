import Subcubic.UpsilonPrefixPart13

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_15 :
    upsilonUpperBlock 100000000 2816 10 = 466422431 ∧
    upsilonUpperBlock 100000000 2826 22 = 1467473781 ∧
    upsilonUpperBlock 100000000 2848 32 = 1848266743 ∧
    upsilonUpperBlock 100000000 2880 32 = 1713784277 ∧
    upsilonUpperBlock 100000000 2912 32 = 2130597961 ∧
    upsilonUpperBlock 100000000 2944 32 = 2133629114 ∧
    upsilonUpperBlock 100000000 2976 32 = 2055064113 ∧
    upsilonUpperBlock 100000000 3008 32 = 1911425512 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2817 : upsilonUpperTerm 100000000 2817 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2818 : upsilonUpperTerm 100000000 2818 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2819 : upsilonUpperTerm 100000000 2819 = 100070973 := by
      rw [upsilonUpperTerm_of_factors _ _ [2819] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2820 : upsilonUpperTerm 100000000 2820 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2821 : upsilonUpperTerm 100000000 2821 = 165925926 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2822 : upsilonUpperTerm 100000000 2822 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2823 : upsilonUpperTerm 100000000 2823 = 200425532 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,941] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2824 : upsilonUpperTerm 100000000 2824 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2825 : upsilonUpperTerm 100000000 2825 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2826 : upsilonUpperTerm 100000000 2826 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2816 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2816 1 = 0 := upsilonUpperBlock_step b0 h2817
    have b2 : upsilonUpperBlock 100000000 2816 2 = 0 := upsilonUpperBlock_step b1 h2818
    have b3 : upsilonUpperBlock 100000000 2816 3 = 100070973 := upsilonUpperBlock_step b2 h2819
    have b4 : upsilonUpperBlock 100000000 2816 4 = 100070973 := upsilonUpperBlock_step b3 h2820
    have b5 : upsilonUpperBlock 100000000 2816 5 = 265996899 := upsilonUpperBlock_step b4 h2821
    have b6 : upsilonUpperBlock 100000000 2816 6 = 265996899 := upsilonUpperBlock_step b5 h2822
    have b7 : upsilonUpperBlock 100000000 2816 7 = 466422431 := upsilonUpperBlock_step b6 h2823
    have b8 : upsilonUpperBlock 100000000 2816 8 = 466422431 := upsilonUpperBlock_step b7 h2824
    have b9 : upsilonUpperBlock 100000000 2816 9 = 466422431 := upsilonUpperBlock_step b8 h2825
    have b10 : upsilonUpperBlock 100000000 2816 10 = 466422431 := upsilonUpperBlock_step b9 h2826
    exact b10
  ·
    have h2827 : upsilonUpperTerm 100000000 2827 = 120937501 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2828 : upsilonUpperTerm 100000000 2828 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2829 : upsilonUpperTerm 100000000 2829 = 229090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2830 : upsilonUpperTerm 100000000 2830 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2831 : upsilonUpperTerm 100000000 2831 = 112612613 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2832 : upsilonUpperTerm 100000000 2832 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2833 : upsilonUpperTerm 100000000 2833 = 100070622 := by
      rw [upsilonUpperTerm_of_factors _ _ [2833] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2834 : upsilonUpperTerm 100000000 2834 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2835 : upsilonUpperTerm 100000000 2835 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2836 : upsilonUpperTerm 100000000 2836 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2837 : upsilonUpperTerm 100000000 2837 = 100070522 := by
      rw [upsilonUpperTerm_of_factors _ _ [2837] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2838 : upsilonUpperTerm 100000000 2838 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2839 : upsilonUpperTerm 100000000 2839 = 113855422 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2840 : upsilonUpperTerm 100000000 2840 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2841 : upsilonUpperTerm 100000000 2841 = 200422833 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,947] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2842 : upsilonUpperTerm 100000000 2842 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2843 : upsilonUpperTerm 100000000 2843 = 100070373 := by
      rw [upsilonUpperTerm_of_factors _ _ [2843] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2844 : upsilonUpperTerm 100000000 2844 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2845 : upsilonUpperTerm 100000000 2845 = 150528170 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,569] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2846 : upsilonUpperTerm 100000000 2846 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2847 : upsilonUpperTerm 100000000 2847 = 239814815 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2848 : upsilonUpperTerm 100000000 2848 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2826 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2826 1 = 120937501 := upsilonUpperBlock_step b0 h2827
    have b2 : upsilonUpperBlock 100000000 2826 2 = 120937501 := upsilonUpperBlock_step b1 h2828
    have b3 : upsilonUpperBlock 100000000 2826 3 = 350028411 := upsilonUpperBlock_step b2 h2829
    have b4 : upsilonUpperBlock 100000000 2826 4 = 350028411 := upsilonUpperBlock_step b3 h2830
    have b5 : upsilonUpperBlock 100000000 2826 5 = 462641024 := upsilonUpperBlock_step b4 h2831
    have b6 : upsilonUpperBlock 100000000 2826 6 = 462641024 := upsilonUpperBlock_step b5 h2832
    have b7 : upsilonUpperBlock 100000000 2826 7 = 562711646 := upsilonUpperBlock_step b6 h2833
    have b8 : upsilonUpperBlock 100000000 2826 8 = 562711646 := upsilonUpperBlock_step b7 h2834
    have b9 : upsilonUpperBlock 100000000 2826 9 = 562711646 := upsilonUpperBlock_step b8 h2835
    have b10 : upsilonUpperBlock 100000000 2826 10 = 562711646 := upsilonUpperBlock_step b9 h2836
    have b11 : upsilonUpperBlock 100000000 2826 11 = 662782168 := upsilonUpperBlock_step b10 h2837
    have b12 : upsilonUpperBlock 100000000 2826 12 = 662782168 := upsilonUpperBlock_step b11 h2838
    have b13 : upsilonUpperBlock 100000000 2826 13 = 776637590 := upsilonUpperBlock_step b12 h2839
    have b14 : upsilonUpperBlock 100000000 2826 14 = 776637590 := upsilonUpperBlock_step b13 h2840
    have b15 : upsilonUpperBlock 100000000 2826 15 = 977060423 := upsilonUpperBlock_step b14 h2841
    have b16 : upsilonUpperBlock 100000000 2826 16 = 977060423 := upsilonUpperBlock_step b15 h2842
    have b17 : upsilonUpperBlock 100000000 2826 17 = 1077130796 := upsilonUpperBlock_step b16 h2843
    have b18 : upsilonUpperBlock 100000000 2826 18 = 1077130796 := upsilonUpperBlock_step b17 h2844
    have b19 : upsilonUpperBlock 100000000 2826 19 = 1227658966 := upsilonUpperBlock_step b18 h2845
    have b20 : upsilonUpperBlock 100000000 2826 20 = 1227658966 := upsilonUpperBlock_step b19 h2846
    have b21 : upsilonUpperBlock 100000000 2826 21 = 1467473781 := upsilonUpperBlock_step b20 h2847
    have b22 : upsilonUpperBlock 100000000 2826 22 = 1467473781 := upsilonUpperBlock_step b21 h2848
    exact b22
  ·
    have h2849 : upsilonUpperTerm 100000000 2849 = 168888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2850 : upsilonUpperTerm 100000000 2850 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2851 : upsilonUpperTerm 100000000 2851 = 100070176 := by
      rw [upsilonUpperTerm_of_factors _ _ [2851] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2852 : upsilonUpperTerm 100000000 2852 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2853 : upsilonUpperTerm 100000000 2853 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2854 : upsilonUpperTerm 100000000 2854 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2855 : upsilonUpperTerm 100000000 2855 = 150526316 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2856 : upsilonUpperTerm 100000000 2856 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2857 : upsilonUpperTerm 100000000 2857 = 100070029 := by
      rw [upsilonUpperTerm_of_factors _ _ [2857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2858 : upsilonUpperTerm 100000000 2858 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2859 : upsilonUpperTerm 100000000 2859 = 200420169 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2860 : upsilonUpperTerm 100000000 2860 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2861 : upsilonUpperTerm 100000000 2861 = 100069931 := by
      rw [upsilonUpperTerm_of_factors _ _ [2861] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2862 : upsilonUpperTerm 100000000 2862 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2863 : upsilonUpperTerm 100000000 2863 = 133986929 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2864 : upsilonUpperTerm 100000000 2864 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2865 : upsilonUpperTerm 100000000 2865 = 303157895 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2866 : upsilonUpperTerm 100000000 2866 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2867 : upsilonUpperTerm 100000000 2867 = 107826087 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2868 : upsilonUpperTerm 100000000 2868 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2869 : upsilonUpperTerm 100000000 2869 = 112592593 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2870 : upsilonUpperTerm 100000000 2870 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2871 : upsilonUpperTerm 100000000 2871 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2872 : upsilonUpperTerm 100000000 2872 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2873 : upsilonUpperTerm 100000000 2873 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2874 : upsilonUpperTerm 100000000 2874 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2875 : upsilonUpperTerm 100000000 2875 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2876 : upsilonUpperTerm 100000000 2876 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2877 : upsilonUpperTerm 100000000 2877 = 270588236 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2878 : upsilonUpperTerm 100000000 2878 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2879 : upsilonUpperTerm 100000000 2879 = 100069493 := by
      rw [upsilonUpperTerm_of_factors _ _ [2879] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2880 : upsilonUpperTerm 100000000 2880 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2848 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2848 1 = 168888889 := upsilonUpperBlock_step b0 h2849
    have b2 : upsilonUpperBlock 100000000 2848 2 = 168888889 := upsilonUpperBlock_step b1 h2850
    have b3 : upsilonUpperBlock 100000000 2848 3 = 268959065 := upsilonUpperBlock_step b2 h2851
    have b4 : upsilonUpperBlock 100000000 2848 4 = 268959065 := upsilonUpperBlock_step b3 h2852
    have b5 : upsilonUpperBlock 100000000 2848 5 = 268959065 := upsilonUpperBlock_step b4 h2853
    have b6 : upsilonUpperBlock 100000000 2848 6 = 268959065 := upsilonUpperBlock_step b5 h2854
    have b7 : upsilonUpperBlock 100000000 2848 7 = 419485381 := upsilonUpperBlock_step b6 h2855
    have b8 : upsilonUpperBlock 100000000 2848 8 = 419485381 := upsilonUpperBlock_step b7 h2856
    have b9 : upsilonUpperBlock 100000000 2848 9 = 519555410 := upsilonUpperBlock_step b8 h2857
    have b10 : upsilonUpperBlock 100000000 2848 10 = 519555410 := upsilonUpperBlock_step b9 h2858
    have b11 : upsilonUpperBlock 100000000 2848 11 = 719975579 := upsilonUpperBlock_step b10 h2859
    have b12 : upsilonUpperBlock 100000000 2848 12 = 719975579 := upsilonUpperBlock_step b11 h2860
    have b13 : upsilonUpperBlock 100000000 2848 13 = 820045510 := upsilonUpperBlock_step b12 h2861
    have b14 : upsilonUpperBlock 100000000 2848 14 = 820045510 := upsilonUpperBlock_step b13 h2862
    have b15 : upsilonUpperBlock 100000000 2848 15 = 954032439 := upsilonUpperBlock_step b14 h2863
    have b16 : upsilonUpperBlock 100000000 2848 16 = 954032439 := upsilonUpperBlock_step b15 h2864
    have b17 : upsilonUpperBlock 100000000 2848 17 = 1257190334 := upsilonUpperBlock_step b16 h2865
    have b18 : upsilonUpperBlock 100000000 2848 18 = 1257190334 := upsilonUpperBlock_step b17 h2866
    have b19 : upsilonUpperBlock 100000000 2848 19 = 1365016421 := upsilonUpperBlock_step b18 h2867
    have b20 : upsilonUpperBlock 100000000 2848 20 = 1365016421 := upsilonUpperBlock_step b19 h2868
    have b21 : upsilonUpperBlock 100000000 2848 21 = 1477609014 := upsilonUpperBlock_step b20 h2869
    have b22 : upsilonUpperBlock 100000000 2848 22 = 1477609014 := upsilonUpperBlock_step b21 h2870
    have b23 : upsilonUpperBlock 100000000 2848 23 = 1477609014 := upsilonUpperBlock_step b22 h2871
    have b24 : upsilonUpperBlock 100000000 2848 24 = 1477609014 := upsilonUpperBlock_step b23 h2872
    have b25 : upsilonUpperBlock 100000000 2848 25 = 1477609014 := upsilonUpperBlock_step b24 h2873
    have b26 : upsilonUpperBlock 100000000 2848 26 = 1477609014 := upsilonUpperBlock_step b25 h2874
    have b27 : upsilonUpperBlock 100000000 2848 27 = 1477609014 := upsilonUpperBlock_step b26 h2875
    have b28 : upsilonUpperBlock 100000000 2848 28 = 1477609014 := upsilonUpperBlock_step b27 h2876
    have b29 : upsilonUpperBlock 100000000 2848 29 = 1748197250 := upsilonUpperBlock_step b28 h2877
    have b30 : upsilonUpperBlock 100000000 2848 30 = 1748197250 := upsilonUpperBlock_step b29 h2878
    have b31 : upsilonUpperBlock 100000000 2848 31 = 1848266743 := upsilonUpperBlock_step b30 h2879
    have b32 : upsilonUpperBlock 100000000 2848 32 = 1848266743 := upsilonUpperBlock_step b31 h2880
    exact b32
  ·
    have h2881 : upsilonUpperTerm 100000000 2881 = 107936508 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2882 : upsilonUpperTerm 100000000 2882 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2883 : upsilonUpperTerm 100000000 2883 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,31,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2884 : upsilonUpperTerm 100000000 2884 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2885 : upsilonUpperTerm 100000000 2885 = 150520834 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,577] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2886 : upsilonUpperTerm 100000000 2886 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2887 : upsilonUpperTerm 100000000 2887 = 100069301 := by
      rw [upsilonUpperTerm_of_factors _ _ [2887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2888 : upsilonUpperTerm 100000000 2888 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2889 : upsilonUpperTerm 100000000 2889 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2890 : upsilonUpperTerm 100000000 2890 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2891 : upsilonUpperTerm 100000000 2891 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2892 : upsilonUpperTerm 100000000 2892 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2893 : upsilonUpperTerm 100000000 2893 = 120916031 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2894 : upsilonUpperTerm 100000000 2894 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2895 : upsilonUpperTerm 100000000 2895 = 303125001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2896 : upsilonUpperTerm 100000000 2896 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2897 : upsilonUpperTerm 100000000 2897 = 100069061 := by
      rw [upsilonUpperTerm_of_factors _ _ [2897] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2898 : upsilonUpperTerm 100000000 2898 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2899 : upsilonUpperTerm 100000000 2899 = 117717718 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2900 : upsilonUpperTerm 100000000 2900 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2901 : upsilonUpperTerm 100000000 2901 = 200414079 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,967] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2902 : upsilonUpperTerm 100000000 2902 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2903 : upsilonUpperTerm 100000000 2903 = 100068918 := by
      rw [upsilonUpperTerm_of_factors _ _ [2903] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2904 : upsilonUpperTerm 100000000 2904 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2905 : upsilonUpperTerm 100000000 2905 = 204878049 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2906 : upsilonUpperTerm 100000000 2906 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2907 : upsilonUpperTerm 100000000 2907 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2908 : upsilonUpperTerm 100000000 2908 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2909 : upsilonUpperTerm 100000000 2909 = 100068776 := by
      rw [upsilonUpperTerm_of_factors _ _ [2909] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2910 : upsilonUpperTerm 100000000 2910 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2911 : upsilonUpperTerm 100000000 2911 = 108000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2912 : upsilonUpperTerm 100000000 2912 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2880 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2880 1 = 107936508 := upsilonUpperBlock_step b0 h2881
    have b2 : upsilonUpperBlock 100000000 2880 2 = 107936508 := upsilonUpperBlock_step b1 h2882
    have b3 : upsilonUpperBlock 100000000 2880 3 = 107936508 := upsilonUpperBlock_step b2 h2883
    have b4 : upsilonUpperBlock 100000000 2880 4 = 107936508 := upsilonUpperBlock_step b3 h2884
    have b5 : upsilonUpperBlock 100000000 2880 5 = 258457342 := upsilonUpperBlock_step b4 h2885
    have b6 : upsilonUpperBlock 100000000 2880 6 = 258457342 := upsilonUpperBlock_step b5 h2886
    have b7 : upsilonUpperBlock 100000000 2880 7 = 358526643 := upsilonUpperBlock_step b6 h2887
    have b8 : upsilonUpperBlock 100000000 2880 8 = 358526643 := upsilonUpperBlock_step b7 h2888
    have b9 : upsilonUpperBlock 100000000 2880 9 = 358526643 := upsilonUpperBlock_step b8 h2889
    have b10 : upsilonUpperBlock 100000000 2880 10 = 358526643 := upsilonUpperBlock_step b9 h2890
    have b11 : upsilonUpperBlock 100000000 2880 11 = 358526643 := upsilonUpperBlock_step b10 h2891
    have b12 : upsilonUpperBlock 100000000 2880 12 = 358526643 := upsilonUpperBlock_step b11 h2892
    have b13 : upsilonUpperBlock 100000000 2880 13 = 479442674 := upsilonUpperBlock_step b12 h2893
    have b14 : upsilonUpperBlock 100000000 2880 14 = 479442674 := upsilonUpperBlock_step b13 h2894
    have b15 : upsilonUpperBlock 100000000 2880 15 = 782567675 := upsilonUpperBlock_step b14 h2895
    have b16 : upsilonUpperBlock 100000000 2880 16 = 782567675 := upsilonUpperBlock_step b15 h2896
    have b17 : upsilonUpperBlock 100000000 2880 17 = 882636736 := upsilonUpperBlock_step b16 h2897
    have b18 : upsilonUpperBlock 100000000 2880 18 = 882636736 := upsilonUpperBlock_step b17 h2898
    have b19 : upsilonUpperBlock 100000000 2880 19 = 1000354454 := upsilonUpperBlock_step b18 h2899
    have b20 : upsilonUpperBlock 100000000 2880 20 = 1000354454 := upsilonUpperBlock_step b19 h2900
    have b21 : upsilonUpperBlock 100000000 2880 21 = 1200768533 := upsilonUpperBlock_step b20 h2901
    have b22 : upsilonUpperBlock 100000000 2880 22 = 1200768533 := upsilonUpperBlock_step b21 h2902
    have b23 : upsilonUpperBlock 100000000 2880 23 = 1300837451 := upsilonUpperBlock_step b22 h2903
    have b24 : upsilonUpperBlock 100000000 2880 24 = 1300837451 := upsilonUpperBlock_step b23 h2904
    have b25 : upsilonUpperBlock 100000000 2880 25 = 1505715500 := upsilonUpperBlock_step b24 h2905
    have b26 : upsilonUpperBlock 100000000 2880 26 = 1505715500 := upsilonUpperBlock_step b25 h2906
    have b27 : upsilonUpperBlock 100000000 2880 27 = 1505715500 := upsilonUpperBlock_step b26 h2907
    have b28 : upsilonUpperBlock 100000000 2880 28 = 1505715500 := upsilonUpperBlock_step b27 h2908
    have b29 : upsilonUpperBlock 100000000 2880 29 = 1605784276 := upsilonUpperBlock_step b28 h2909
    have b30 : upsilonUpperBlock 100000000 2880 30 = 1605784276 := upsilonUpperBlock_step b29 h2910
    have b31 : upsilonUpperBlock 100000000 2880 31 = 1713784277 := upsilonUpperBlock_step b30 h2911
    have b32 : upsilonUpperBlock 100000000 2880 32 = 1713784277 := upsilonUpperBlock_step b31 h2912
    exact b32
  ·
    have h2913 : upsilonUpperTerm 100000000 2913 = 200412372 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2914 : upsilonUpperTerm 100000000 2914 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2915 : upsilonUpperTerm 100000000 2915 = 186923077 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2916 : upsilonUpperTerm 100000000 2916 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2917 : upsilonUpperTerm 100000000 2917 = 100068588 := by
      rw [upsilonUpperTerm_of_factors _ _ [2917] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2918 : upsilonUpperTerm 100000000 2918 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2919 : upsilonUpperTerm 100000000 2919 = 270531401 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2920 : upsilonUpperTerm 100000000 2920 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2921 : upsilonUpperTerm 100000000 2921 = 110822511 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2922 : upsilonUpperTerm 100000000 2922 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2923 : upsilonUpperTerm 100000000 2923 = 108262109 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2924 : upsilonUpperTerm 100000000 2924 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2925 : upsilonUpperTerm 100000000 2925 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2926 : upsilonUpperTerm 100000000 2926 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2927 : upsilonUpperTerm 100000000 2927 = 100068353 := by
      rw [upsilonUpperTerm_of_factors _ _ [2927] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2928 : upsilonUpperTerm 100000000 2928 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2929 : upsilonUpperTerm 100000000 2929 = 109285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2930 : upsilonUpperTerm 100000000 2930 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2931 : upsilonUpperTerm 100000000 2931 = 200409837 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,977] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2932 : upsilonUpperTerm 100000000 2932 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2933 : upsilonUpperTerm 100000000 2933 = 133971292 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2934 : upsilonUpperTerm 100000000 2934 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2935 : upsilonUpperTerm 100000000 2935 = 150511946 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,587] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2936 : upsilonUpperTerm 100000000 2936 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2937 : upsilonUpperTerm 100000000 2937 = 245454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2938 : upsilonUpperTerm 100000000 2938 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2939 : upsilonUpperTerm 100000000 2939 = 100068074 := by
      rw [upsilonUpperTerm_of_factors _ _ [2939] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2940 : upsilonUpperTerm 100000000 2940 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2941 : upsilonUpperTerm 100000000 2941 = 113808140 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2942 : upsilonUpperTerm 100000000 2942 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2943 : upsilonUpperTerm 100000000 2943 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2944 : upsilonUpperTerm 100000000 2944 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2912 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2912 1 = 200412372 := upsilonUpperBlock_step b0 h2913
    have b2 : upsilonUpperBlock 100000000 2912 2 = 200412372 := upsilonUpperBlock_step b1 h2914
    have b3 : upsilonUpperBlock 100000000 2912 3 = 387335449 := upsilonUpperBlock_step b2 h2915
    have b4 : upsilonUpperBlock 100000000 2912 4 = 387335449 := upsilonUpperBlock_step b3 h2916
    have b5 : upsilonUpperBlock 100000000 2912 5 = 487404037 := upsilonUpperBlock_step b4 h2917
    have b6 : upsilonUpperBlock 100000000 2912 6 = 487404037 := upsilonUpperBlock_step b5 h2918
    have b7 : upsilonUpperBlock 100000000 2912 7 = 757935438 := upsilonUpperBlock_step b6 h2919
    have b8 : upsilonUpperBlock 100000000 2912 8 = 757935438 := upsilonUpperBlock_step b7 h2920
    have b9 : upsilonUpperBlock 100000000 2912 9 = 868757949 := upsilonUpperBlock_step b8 h2921
    have b10 : upsilonUpperBlock 100000000 2912 10 = 868757949 := upsilonUpperBlock_step b9 h2922
    have b11 : upsilonUpperBlock 100000000 2912 11 = 977020058 := upsilonUpperBlock_step b10 h2923
    have b12 : upsilonUpperBlock 100000000 2912 12 = 977020058 := upsilonUpperBlock_step b11 h2924
    have b13 : upsilonUpperBlock 100000000 2912 13 = 977020058 := upsilonUpperBlock_step b12 h2925
    have b14 : upsilonUpperBlock 100000000 2912 14 = 977020058 := upsilonUpperBlock_step b13 h2926
    have b15 : upsilonUpperBlock 100000000 2912 15 = 1077088411 := upsilonUpperBlock_step b14 h2927
    have b16 : upsilonUpperBlock 100000000 2912 16 = 1077088411 := upsilonUpperBlock_step b15 h2928
    have b17 : upsilonUpperBlock 100000000 2912 17 = 1186374126 := upsilonUpperBlock_step b16 h2929
    have b18 : upsilonUpperBlock 100000000 2912 18 = 1186374126 := upsilonUpperBlock_step b17 h2930
    have b19 : upsilonUpperBlock 100000000 2912 19 = 1386783963 := upsilonUpperBlock_step b18 h2931
    have b20 : upsilonUpperBlock 100000000 2912 20 = 1386783963 := upsilonUpperBlock_step b19 h2932
    have b21 : upsilonUpperBlock 100000000 2912 21 = 1520755255 := upsilonUpperBlock_step b20 h2933
    have b22 : upsilonUpperBlock 100000000 2912 22 = 1520755255 := upsilonUpperBlock_step b21 h2934
    have b23 : upsilonUpperBlock 100000000 2912 23 = 1671267201 := upsilonUpperBlock_step b22 h2935
    have b24 : upsilonUpperBlock 100000000 2912 24 = 1671267201 := upsilonUpperBlock_step b23 h2936
    have b25 : upsilonUpperBlock 100000000 2912 25 = 1916721747 := upsilonUpperBlock_step b24 h2937
    have b26 : upsilonUpperBlock 100000000 2912 26 = 1916721747 := upsilonUpperBlock_step b25 h2938
    have b27 : upsilonUpperBlock 100000000 2912 27 = 2016789821 := upsilonUpperBlock_step b26 h2939
    have b28 : upsilonUpperBlock 100000000 2912 28 = 2016789821 := upsilonUpperBlock_step b27 h2940
    have b29 : upsilonUpperBlock 100000000 2912 29 = 2130597961 := upsilonUpperBlock_step b28 h2941
    have b30 : upsilonUpperBlock 100000000 2912 30 = 2130597961 := upsilonUpperBlock_step b29 h2942
    have b31 : upsilonUpperBlock 100000000 2912 31 = 2130597961 := upsilonUpperBlock_step b30 h2943
    have b32 : upsilonUpperBlock 100000000 2912 32 = 2130597961 := upsilonUpperBlock_step b31 h2944
    exact b32
  ·
    have h2945 : upsilonUpperTerm 100000000 2945 = 177777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2946 : upsilonUpperTerm 100000000 2946 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2947 : upsilonUpperTerm 100000000 2947 = 133968254 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2948 : upsilonUpperTerm 100000000 2948 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2949 : upsilonUpperTerm 100000000 2949 = 200407332 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,983] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2950 : upsilonUpperTerm 100000000 2950 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2951 : upsilonUpperTerm 100000000 2951 = 117699116 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2952 : upsilonUpperTerm 100000000 2952 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2953 : upsilonUpperTerm 100000000 2953 = 100067751 := by
      rw [upsilonUpperTerm_of_factors _ _ [2953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2954 : upsilonUpperTerm 100000000 2954 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2955 : upsilonUpperTerm 100000000 2955 = 303061225 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2956 : upsilonUpperTerm 100000000 2956 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2957 : upsilonUpperTerm 100000000 2957 = 100067659 := by
      rw [upsilonUpperTerm_of_factors _ _ [2957] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2958 : upsilonUpperTerm 100000000 2958 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2959 : upsilonUpperTerm 100000000 2959 = 120895523 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2960 : upsilonUpperTerm 100000000 2960 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2961 : upsilonUpperTerm 100000000 2961 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2962 : upsilonUpperTerm 100000000 2962 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2963 : upsilonUpperTerm 100000000 2963 = 100067522 := by
      rw [upsilonUpperTerm_of_factors _ _ [2963] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2964 : upsilonUpperTerm 100000000 2964 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2965 : upsilonUpperTerm 100000000 2965 = 150506757 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2966 : upsilonUpperTerm 100000000 2966 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2967 : upsilonUpperTerm 100000000 2967 = 228571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2968 : upsilonUpperTerm 100000000 2968 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2969 : upsilonUpperTerm 100000000 2969 = 100067386 := by
      rw [upsilonUpperTerm_of_factors _ _ [2969] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2970 : upsilonUpperTerm 100000000 2970 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2971 : upsilonUpperTerm 100000000 2971 = 100067341 := by
      rw [upsilonUpperTerm_of_factors _ _ [2971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2972 : upsilonUpperTerm 100000000 2972 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2973 : upsilonUpperTerm 100000000 2973 = 200404041 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,991] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2974 : upsilonUpperTerm 100000000 2974 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2975 : upsilonUpperTerm 100000000 2975 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2976 : upsilonUpperTerm 100000000 2976 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2944 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2944 1 = 177777778 := upsilonUpperBlock_step b0 h2945
    have b2 : upsilonUpperBlock 100000000 2944 2 = 177777778 := upsilonUpperBlock_step b1 h2946
    have b3 : upsilonUpperBlock 100000000 2944 3 = 311746032 := upsilonUpperBlock_step b2 h2947
    have b4 : upsilonUpperBlock 100000000 2944 4 = 311746032 := upsilonUpperBlock_step b3 h2948
    have b5 : upsilonUpperBlock 100000000 2944 5 = 512153364 := upsilonUpperBlock_step b4 h2949
    have b6 : upsilonUpperBlock 100000000 2944 6 = 512153364 := upsilonUpperBlock_step b5 h2950
    have b7 : upsilonUpperBlock 100000000 2944 7 = 629852480 := upsilonUpperBlock_step b6 h2951
    have b8 : upsilonUpperBlock 100000000 2944 8 = 629852480 := upsilonUpperBlock_step b7 h2952
    have b9 : upsilonUpperBlock 100000000 2944 9 = 729920231 := upsilonUpperBlock_step b8 h2953
    have b10 : upsilonUpperBlock 100000000 2944 10 = 729920231 := upsilonUpperBlock_step b9 h2954
    have b11 : upsilonUpperBlock 100000000 2944 11 = 1032981456 := upsilonUpperBlock_step b10 h2955
    have b12 : upsilonUpperBlock 100000000 2944 12 = 1032981456 := upsilonUpperBlock_step b11 h2956
    have b13 : upsilonUpperBlock 100000000 2944 13 = 1133049115 := upsilonUpperBlock_step b12 h2957
    have b14 : upsilonUpperBlock 100000000 2944 14 = 1133049115 := upsilonUpperBlock_step b13 h2958
    have b15 : upsilonUpperBlock 100000000 2944 15 = 1253944638 := upsilonUpperBlock_step b14 h2959
    have b16 : upsilonUpperBlock 100000000 2944 16 = 1253944638 := upsilonUpperBlock_step b15 h2960
    have b17 : upsilonUpperBlock 100000000 2944 17 = 1253944638 := upsilonUpperBlock_step b16 h2961
    have b18 : upsilonUpperBlock 100000000 2944 18 = 1253944638 := upsilonUpperBlock_step b17 h2962
    have b19 : upsilonUpperBlock 100000000 2944 19 = 1354012160 := upsilonUpperBlock_step b18 h2963
    have b20 : upsilonUpperBlock 100000000 2944 20 = 1354012160 := upsilonUpperBlock_step b19 h2964
    have b21 : upsilonUpperBlock 100000000 2944 21 = 1504518917 := upsilonUpperBlock_step b20 h2965
    have b22 : upsilonUpperBlock 100000000 2944 22 = 1504518917 := upsilonUpperBlock_step b21 h2966
    have b23 : upsilonUpperBlock 100000000 2944 23 = 1733090346 := upsilonUpperBlock_step b22 h2967
    have b24 : upsilonUpperBlock 100000000 2944 24 = 1733090346 := upsilonUpperBlock_step b23 h2968
    have b25 : upsilonUpperBlock 100000000 2944 25 = 1833157732 := upsilonUpperBlock_step b24 h2969
    have b26 : upsilonUpperBlock 100000000 2944 26 = 1833157732 := upsilonUpperBlock_step b25 h2970
    have b27 : upsilonUpperBlock 100000000 2944 27 = 1933225073 := upsilonUpperBlock_step b26 h2971
    have b28 : upsilonUpperBlock 100000000 2944 28 = 1933225073 := upsilonUpperBlock_step b27 h2972
    have b29 : upsilonUpperBlock 100000000 2944 29 = 2133629114 := upsilonUpperBlock_step b28 h2973
    have b30 : upsilonUpperBlock 100000000 2944 30 = 2133629114 := upsilonUpperBlock_step b29 h2974
    have b31 : upsilonUpperBlock 100000000 2944 31 = 2133629114 := upsilonUpperBlock_step b30 h2975
    have b32 : upsilonUpperBlock 100000000 2944 32 = 2133629114 := upsilonUpperBlock_step b31 h2976
    exact b32
  ·
    have h2977 : upsilonUpperTerm 100000000 2977 = 117690059 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2978 : upsilonUpperTerm 100000000 2978 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2979 : upsilonUpperTerm 100000000 2979 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2980 : upsilonUpperTerm 100000000 2980 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2981 : upsilonUpperTerm 100000000 2981 = 120888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2982 : upsilonUpperTerm 100000000 2982 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2983 : upsilonUpperTerm 100000000 2983 = 112535613 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2984 : upsilonUpperTerm 100000000 2984 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2985 : upsilonUpperTerm 100000000 2985 = 303030304 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2986 : upsilonUpperTerm 100000000 2986 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2987 : upsilonUpperTerm 100000000 2987 = 109243698 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2988 : upsilonUpperTerm 100000000 2988 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2989 : upsilonUpperTerm 100000000 2989 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2990 : upsilonUpperTerm 100000000 2990 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2991 : upsilonUpperTerm 100000000 2991 = 200401607 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2992 : upsilonUpperTerm 100000000 2992 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2993 : upsilonUpperTerm 100000000 2993 = 107916667 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2994 : upsilonUpperTerm 100000000 2994 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2995 : upsilonUpperTerm 100000000 2995 = 150501673 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,599] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2996 : upsilonUpperTerm 100000000 2996 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2997 : upsilonUpperTerm 100000000 2997 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2998 : upsilonUpperTerm 100000000 2998 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2999 : upsilonUpperTerm 100000000 2999 = 100066712 := by
      rw [upsilonUpperTerm_of_factors _ _ [2999] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3000 : upsilonUpperTerm 100000000 3000 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3001 : upsilonUpperTerm 100000000 3001 = 100066667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3001] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3002 : upsilonUpperTerm 100000000 3002 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3003 : upsilonUpperTerm 100000000 3003 = 373333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3004 : upsilonUpperTerm 100000000 3004 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3005 : upsilonUpperTerm 100000000 3005 = 150500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,601] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3006 : upsilonUpperTerm 100000000 3006 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3007 : upsilonUpperTerm 100000000 3007 = 108888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3008 : upsilonUpperTerm 100000000 3008 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2976 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2976 1 = 117690059 := upsilonUpperBlock_step b0 h2977
    have b2 : upsilonUpperBlock 100000000 2976 2 = 117690059 := upsilonUpperBlock_step b1 h2978
    have b3 : upsilonUpperBlock 100000000 2976 3 = 117690059 := upsilonUpperBlock_step b2 h2979
    have b4 : upsilonUpperBlock 100000000 2976 4 = 117690059 := upsilonUpperBlock_step b3 h2980
    have b5 : upsilonUpperBlock 100000000 2976 5 = 238578948 := upsilonUpperBlock_step b4 h2981
    have b6 : upsilonUpperBlock 100000000 2976 6 = 238578948 := upsilonUpperBlock_step b5 h2982
    have b7 : upsilonUpperBlock 100000000 2976 7 = 351114561 := upsilonUpperBlock_step b6 h2983
    have b8 : upsilonUpperBlock 100000000 2976 8 = 351114561 := upsilonUpperBlock_step b7 h2984
    have b9 : upsilonUpperBlock 100000000 2976 9 = 654144865 := upsilonUpperBlock_step b8 h2985
    have b10 : upsilonUpperBlock 100000000 2976 10 = 654144865 := upsilonUpperBlock_step b9 h2986
    have b11 : upsilonUpperBlock 100000000 2976 11 = 763388563 := upsilonUpperBlock_step b10 h2987
    have b12 : upsilonUpperBlock 100000000 2976 12 = 763388563 := upsilonUpperBlock_step b11 h2988
    have b13 : upsilonUpperBlock 100000000 2976 13 = 763388563 := upsilonUpperBlock_step b12 h2989
    have b14 : upsilonUpperBlock 100000000 2976 14 = 763388563 := upsilonUpperBlock_step b13 h2990
    have b15 : upsilonUpperBlock 100000000 2976 15 = 963790170 := upsilonUpperBlock_step b14 h2991
    have b16 : upsilonUpperBlock 100000000 2976 16 = 963790170 := upsilonUpperBlock_step b15 h2992
    have b17 : upsilonUpperBlock 100000000 2976 17 = 1071706837 := upsilonUpperBlock_step b16 h2993
    have b18 : upsilonUpperBlock 100000000 2976 18 = 1071706837 := upsilonUpperBlock_step b17 h2994
    have b19 : upsilonUpperBlock 100000000 2976 19 = 1222208510 := upsilonUpperBlock_step b18 h2995
    have b20 : upsilonUpperBlock 100000000 2976 20 = 1222208510 := upsilonUpperBlock_step b19 h2996
    have b21 : upsilonUpperBlock 100000000 2976 21 = 1222208510 := upsilonUpperBlock_step b20 h2997
    have b22 : upsilonUpperBlock 100000000 2976 22 = 1222208510 := upsilonUpperBlock_step b21 h2998
    have b23 : upsilonUpperBlock 100000000 2976 23 = 1322275222 := upsilonUpperBlock_step b22 h2999
    have b24 : upsilonUpperBlock 100000000 2976 24 = 1322275222 := upsilonUpperBlock_step b23 h3000
    have b25 : upsilonUpperBlock 100000000 2976 25 = 1422341889 := upsilonUpperBlock_step b24 h3001
    have b26 : upsilonUpperBlock 100000000 2976 26 = 1422341889 := upsilonUpperBlock_step b25 h3002
    have b27 : upsilonUpperBlock 100000000 2976 27 = 1795675223 := upsilonUpperBlock_step b26 h3003
    have b28 : upsilonUpperBlock 100000000 2976 28 = 1795675223 := upsilonUpperBlock_step b27 h3004
    have b29 : upsilonUpperBlock 100000000 2976 29 = 1946175224 := upsilonUpperBlock_step b28 h3005
    have b30 : upsilonUpperBlock 100000000 2976 30 = 1946175224 := upsilonUpperBlock_step b29 h3006
    have b31 : upsilonUpperBlock 100000000 2976 31 = 2055064113 := upsilonUpperBlock_step b30 h3007
    have b32 : upsilonUpperBlock 100000000 2976 32 = 2055064113 := upsilonUpperBlock_step b31 h3008
    exact b32
  ·
    have h3009 : upsilonUpperTerm 100000000 3009 = 232758621 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3010 : upsilonUpperTerm 100000000 3010 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3011 : upsilonUpperTerm 100000000 3011 = 100066446 := by
      rw [upsilonUpperTerm_of_factors _ _ [3011] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3012 : upsilonUpperTerm 100000000 3012 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3013 : upsilonUpperTerm 100000000 3013 = 110769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3014 : upsilonUpperTerm 100000000 3014 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3015 : upsilonUpperTerm 100000000 3015 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3016 : upsilonUpperTerm 100000000 3016 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3017 : upsilonUpperTerm 100000000 3017 = 133953489 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3018 : upsilonUpperTerm 100000000 3018 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3019 : upsilonUpperTerm 100000000 3019 = 100066270 := by
      rw [upsilonUpperTerm_of_factors _ _ [3019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3020 : upsilonUpperTerm 100000000 3020 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3021 : upsilonUpperTerm 100000000 3021 = 230769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3022 : upsilonUpperTerm 100000000 3022 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3023 : upsilonUpperTerm 100000000 3023 = 100066182 := by
      rw [upsilonUpperTerm_of_factors _ _ [3023] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3024 : upsilonUpperTerm 100000000 3024 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3025 : upsilonUpperTerm 100000000 3025 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3026 : upsilonUpperTerm 100000000 3026 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3027 : upsilonUpperTerm 100000000 3027 = 200396826 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1009] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3028 : upsilonUpperTerm 100000000 3028 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3029 : upsilonUpperTerm 100000000 3029 = 117672414 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3030 : upsilonUpperTerm 100000000 3030 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3031 : upsilonUpperTerm 100000000 3031 = 133950618 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3032 : upsilonUpperTerm 100000000 3032 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3033 : upsilonUpperTerm 100000000 3033 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3034 : upsilonUpperTerm 100000000 3034 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3035 : upsilonUpperTerm 100000000 3035 = 150495050 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,607] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3036 : upsilonUpperTerm 100000000 3036 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3037 : upsilonUpperTerm 100000000 3037 = 100065877 := by
      rw [upsilonUpperTerm_of_factors _ _ [3037] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3038 : upsilonUpperTerm 100000000 3038 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3039 : upsilonUpperTerm 100000000 3039 = 200395257 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1013] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3040 : upsilonUpperTerm 100000000 3040 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3008 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3008 1 = 232758621 := upsilonUpperBlock_step b0 h3009
    have b2 : upsilonUpperBlock 100000000 3008 2 = 232758621 := upsilonUpperBlock_step b1 h3010
    have b3 : upsilonUpperBlock 100000000 3008 3 = 332825067 := upsilonUpperBlock_step b2 h3011
    have b4 : upsilonUpperBlock 100000000 3008 4 = 332825067 := upsilonUpperBlock_step b3 h3012
    have b5 : upsilonUpperBlock 100000000 3008 5 = 443594298 := upsilonUpperBlock_step b4 h3013
    have b6 : upsilonUpperBlock 100000000 3008 6 = 443594298 := upsilonUpperBlock_step b5 h3014
    have b7 : upsilonUpperBlock 100000000 3008 7 = 443594298 := upsilonUpperBlock_step b6 h3015
    have b8 : upsilonUpperBlock 100000000 3008 8 = 443594298 := upsilonUpperBlock_step b7 h3016
    have b9 : upsilonUpperBlock 100000000 3008 9 = 577547787 := upsilonUpperBlock_step b8 h3017
    have b10 : upsilonUpperBlock 100000000 3008 10 = 577547787 := upsilonUpperBlock_step b9 h3018
    have b11 : upsilonUpperBlock 100000000 3008 11 = 677614057 := upsilonUpperBlock_step b10 h3019
    have b12 : upsilonUpperBlock 100000000 3008 12 = 677614057 := upsilonUpperBlock_step b11 h3020
    have b13 : upsilonUpperBlock 100000000 3008 13 = 908383288 := upsilonUpperBlock_step b12 h3021
    have b14 : upsilonUpperBlock 100000000 3008 14 = 908383288 := upsilonUpperBlock_step b13 h3022
    have b15 : upsilonUpperBlock 100000000 3008 15 = 1008449470 := upsilonUpperBlock_step b14 h3023
    have b16 : upsilonUpperBlock 100000000 3008 16 = 1008449470 := upsilonUpperBlock_step b15 h3024
    have b17 : upsilonUpperBlock 100000000 3008 17 = 1008449470 := upsilonUpperBlock_step b16 h3025
    have b18 : upsilonUpperBlock 100000000 3008 18 = 1008449470 := upsilonUpperBlock_step b17 h3026
    have b19 : upsilonUpperBlock 100000000 3008 19 = 1208846296 := upsilonUpperBlock_step b18 h3027
    have b20 : upsilonUpperBlock 100000000 3008 20 = 1208846296 := upsilonUpperBlock_step b19 h3028
    have b21 : upsilonUpperBlock 100000000 3008 21 = 1326518710 := upsilonUpperBlock_step b20 h3029
    have b22 : upsilonUpperBlock 100000000 3008 22 = 1326518710 := upsilonUpperBlock_step b21 h3030
    have b23 : upsilonUpperBlock 100000000 3008 23 = 1460469328 := upsilonUpperBlock_step b22 h3031
    have b24 : upsilonUpperBlock 100000000 3008 24 = 1460469328 := upsilonUpperBlock_step b23 h3032
    have b25 : upsilonUpperBlock 100000000 3008 25 = 1460469328 := upsilonUpperBlock_step b24 h3033
    have b26 : upsilonUpperBlock 100000000 3008 26 = 1460469328 := upsilonUpperBlock_step b25 h3034
    have b27 : upsilonUpperBlock 100000000 3008 27 = 1610964378 := upsilonUpperBlock_step b26 h3035
    have b28 : upsilonUpperBlock 100000000 3008 28 = 1610964378 := upsilonUpperBlock_step b27 h3036
    have b29 : upsilonUpperBlock 100000000 3008 29 = 1711030255 := upsilonUpperBlock_step b28 h3037
    have b30 : upsilonUpperBlock 100000000 3008 30 = 1711030255 := upsilonUpperBlock_step b29 h3038
    have b31 : upsilonUpperBlock 100000000 3008 31 = 1911425512 := upsilonUpperBlock_step b30 h3039
    have b32 : upsilonUpperBlock 100000000 3008 32 = 1911425512 := upsilonUpperBlock_step b31 h3040
    exact b32

end Subcubic.UpsilonFinite
