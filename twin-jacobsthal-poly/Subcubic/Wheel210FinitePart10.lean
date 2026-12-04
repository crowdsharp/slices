import Subcubic.Wheel210FinitePart09

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_10 :
    wheelScaledBlock 100000000 854 42 = 1178655 ∧
    wheelScaledBlock 100000000 896 63 = 1570537 ∧
    wheelScaledBlock 100000000 959 1 = 0 ∧
    wheelScaledBlock 100000000 960 64 = 1443059 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h855 : wheelScaledTerm 100000000 855 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h856 : wheelScaledTerm 100000000 856 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h857 : wheelScaledTerm 100000000 857 = 116822 := by
      rw [wheelScaledTerm_of_factors _ _ [857] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h858 : wheelScaledTerm 100000000 858 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h859 : wheelScaledTerm 100000000 859 = 116550 := by
      rw [wheelScaledTerm_of_factors _ _ [859] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h860 : wheelScaledTerm 100000000 860 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h861 : wheelScaledTerm 100000000 861 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h862 : wheelScaledTerm 100000000 862 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h863 : wheelScaledTerm 100000000 863 = 116009 := by
      rw [wheelScaledTerm_of_factors _ _ [863] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h864 : wheelScaledTerm 100000000 864 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h865 : wheelScaledTerm 100000000 865 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h866 : wheelScaledTerm 100000000 866 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h867 : wheelScaledTerm 100000000 867 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h868 : wheelScaledTerm 100000000 868 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h869 : wheelScaledTerm 100000000 869 = 128205 := by
      rw [wheelScaledTerm_of_factors _ _ [11,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h870 : wheelScaledTerm 100000000 870 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h871 : wheelScaledTerm 100000000 871 = 126262 := by
      rw [wheelScaledTerm_of_factors _ _ [13,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h872 : wheelScaledTerm 100000000 872 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h873 : wheelScaledTerm 100000000 873 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h874 : wheelScaledTerm 100000000 874 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h875 : wheelScaledTerm 100000000 875 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h876 : wheelScaledTerm 100000000 876 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h877 : wheelScaledTerm 100000000 877 = 114155 := by
      rw [wheelScaledTerm_of_factors _ _ [877] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h878 : wheelScaledTerm 100000000 878 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h879 : wheelScaledTerm 100000000 879 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h880 : wheelScaledTerm 100000000 880 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h881 : wheelScaledTerm 100000000 881 = 113636 := by
      rw [wheelScaledTerm_of_factors _ _ [881] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h882 : wheelScaledTerm 100000000 882 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h883 : wheelScaledTerm 100000000 883 = 113378 := by
      rw [wheelScaledTerm_of_factors _ _ [883] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h884 : wheelScaledTerm 100000000 884 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h885 : wheelScaledTerm 100000000 885 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h886 : wheelScaledTerm 100000000 886 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h887 : wheelScaledTerm 100000000 887 = 112866 := by
      rw [wheelScaledTerm_of_factors _ _ [887] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h888 : wheelScaledTerm 100000000 888 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h889 : wheelScaledTerm 100000000 889 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h890 : wheelScaledTerm 100000000 890 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h891 : wheelScaledTerm 100000000 891 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h892 : wheelScaledTerm 100000000 892 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h893 : wheelScaledTerm 100000000 893 = 120772 := by
      rw [wheelScaledTerm_of_factors _ _ [19,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h894 : wheelScaledTerm 100000000 894 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h895 : wheelScaledTerm 100000000 895 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h896 : wheelScaledTerm 100000000 896 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 854 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 854 1 = 0 := wheelScaledBlock_step b0 h855
    have b2 : wheelScaledBlock 100000000 854 2 = 0 := wheelScaledBlock_step b1 h856
    have b3 : wheelScaledBlock 100000000 854 3 = 116822 := wheelScaledBlock_step b2 h857
    have b4 : wheelScaledBlock 100000000 854 4 = 116822 := wheelScaledBlock_step b3 h858
    have b5 : wheelScaledBlock 100000000 854 5 = 233372 := wheelScaledBlock_step b4 h859
    have b6 : wheelScaledBlock 100000000 854 6 = 233372 := wheelScaledBlock_step b5 h860
    have b7 : wheelScaledBlock 100000000 854 7 = 233372 := wheelScaledBlock_step b6 h861
    have b8 : wheelScaledBlock 100000000 854 8 = 233372 := wheelScaledBlock_step b7 h862
    have b9 : wheelScaledBlock 100000000 854 9 = 349381 := wheelScaledBlock_step b8 h863
    have b10 : wheelScaledBlock 100000000 854 10 = 349381 := wheelScaledBlock_step b9 h864
    have b11 : wheelScaledBlock 100000000 854 11 = 349381 := wheelScaledBlock_step b10 h865
    have b12 : wheelScaledBlock 100000000 854 12 = 349381 := wheelScaledBlock_step b11 h866
    have b13 : wheelScaledBlock 100000000 854 13 = 349381 := wheelScaledBlock_step b12 h867
    have b14 : wheelScaledBlock 100000000 854 14 = 349381 := wheelScaledBlock_step b13 h868
    have b15 : wheelScaledBlock 100000000 854 15 = 477586 := wheelScaledBlock_step b14 h869
    have b16 : wheelScaledBlock 100000000 854 16 = 477586 := wheelScaledBlock_step b15 h870
    have b17 : wheelScaledBlock 100000000 854 17 = 603848 := wheelScaledBlock_step b16 h871
    have b18 : wheelScaledBlock 100000000 854 18 = 603848 := wheelScaledBlock_step b17 h872
    have b19 : wheelScaledBlock 100000000 854 19 = 603848 := wheelScaledBlock_step b18 h873
    have b20 : wheelScaledBlock 100000000 854 20 = 603848 := wheelScaledBlock_step b19 h874
    have b21 : wheelScaledBlock 100000000 854 21 = 603848 := wheelScaledBlock_step b20 h875
    have b22 : wheelScaledBlock 100000000 854 22 = 603848 := wheelScaledBlock_step b21 h876
    have b23 : wheelScaledBlock 100000000 854 23 = 718003 := wheelScaledBlock_step b22 h877
    have b24 : wheelScaledBlock 100000000 854 24 = 718003 := wheelScaledBlock_step b23 h878
    have b25 : wheelScaledBlock 100000000 854 25 = 718003 := wheelScaledBlock_step b24 h879
    have b26 : wheelScaledBlock 100000000 854 26 = 718003 := wheelScaledBlock_step b25 h880
    have b27 : wheelScaledBlock 100000000 854 27 = 831639 := wheelScaledBlock_step b26 h881
    have b28 : wheelScaledBlock 100000000 854 28 = 831639 := wheelScaledBlock_step b27 h882
    have b29 : wheelScaledBlock 100000000 854 29 = 945017 := wheelScaledBlock_step b28 h883
    have b30 : wheelScaledBlock 100000000 854 30 = 945017 := wheelScaledBlock_step b29 h884
    have b31 : wheelScaledBlock 100000000 854 31 = 945017 := wheelScaledBlock_step b30 h885
    have b32 : wheelScaledBlock 100000000 854 32 = 945017 := wheelScaledBlock_step b31 h886
    have b33 : wheelScaledBlock 100000000 854 33 = 1057883 := wheelScaledBlock_step b32 h887
    have b34 : wheelScaledBlock 100000000 854 34 = 1057883 := wheelScaledBlock_step b33 h888
    have b35 : wheelScaledBlock 100000000 854 35 = 1057883 := wheelScaledBlock_step b34 h889
    have b36 : wheelScaledBlock 100000000 854 36 = 1057883 := wheelScaledBlock_step b35 h890
    have b37 : wheelScaledBlock 100000000 854 37 = 1057883 := wheelScaledBlock_step b36 h891
    have b38 : wheelScaledBlock 100000000 854 38 = 1057883 := wheelScaledBlock_step b37 h892
    have b39 : wheelScaledBlock 100000000 854 39 = 1178655 := wheelScaledBlock_step b38 h893
    have b40 : wheelScaledBlock 100000000 854 40 = 1178655 := wheelScaledBlock_step b39 h894
    have b41 : wheelScaledBlock 100000000 854 41 = 1178655 := wheelScaledBlock_step b40 h895
    have b42 : wheelScaledBlock 100000000 854 42 = 1178655 := wheelScaledBlock_step b41 h896
    exact b42
  ·
    have h897 : wheelScaledTerm 100000000 897 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h898 : wheelScaledTerm 100000000 898 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h899 : wheelScaledTerm 100000000 899 = 119047 := by
      rw [wheelScaledTerm_of_factors _ _ [29,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h900 : wheelScaledTerm 100000000 900 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h901 : wheelScaledTerm 100000000 901 = 120192 := by
      rw [wheelScaledTerm_of_factors _ _ [17,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h902 : wheelScaledTerm 100000000 902 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h903 : wheelScaledTerm 100000000 903 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h904 : wheelScaledTerm 100000000 904 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h905 : wheelScaledTerm 100000000 905 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h906 : wheelScaledTerm 100000000 906 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h907 : wheelScaledTerm 100000000 907 = 110375 := by
      rw [wheelScaledTerm_of_factors _ _ [907] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h908 : wheelScaledTerm 100000000 908 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h909 : wheelScaledTerm 100000000 909 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h910 : wheelScaledTerm 100000000 910 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h911 : wheelScaledTerm 100000000 911 = 109890 := by
      rw [wheelScaledTerm_of_factors _ _ [911] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h912 : wheelScaledTerm 100000000 912 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h913 : wheelScaledTerm 100000000 913 = 121951 := by
      rw [wheelScaledTerm_of_factors _ _ [11,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h914 : wheelScaledTerm 100000000 914 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h915 : wheelScaledTerm 100000000 915 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h916 : wheelScaledTerm 100000000 916 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h917 : wheelScaledTerm 100000000 917 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h918 : wheelScaledTerm 100000000 918 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h919 : wheelScaledTerm 100000000 919 = 108932 := by
      rw [wheelScaledTerm_of_factors _ _ [919] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h920 : wheelScaledTerm 100000000 920 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h921 : wheelScaledTerm 100000000 921 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h922 : wheelScaledTerm 100000000 922 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h923 : wheelScaledTerm 100000000 923 = 119047 := by
      rw [wheelScaledTerm_of_factors _ _ [13,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h924 : wheelScaledTerm 100000000 924 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h925 : wheelScaledTerm 100000000 925 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h926 : wheelScaledTerm 100000000 926 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h927 : wheelScaledTerm 100000000 927 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h928 : wheelScaledTerm 100000000 928 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h929 : wheelScaledTerm 100000000 929 = 107758 := by
      rw [wheelScaledTerm_of_factors _ _ [929] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h930 : wheelScaledTerm 100000000 930 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h931 : wheelScaledTerm 100000000 931 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h932 : wheelScaledTerm 100000000 932 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h933 : wheelScaledTerm 100000000 933 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h934 : wheelScaledTerm 100000000 934 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h935 : wheelScaledTerm 100000000 935 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h936 : wheelScaledTerm 100000000 936 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h937 : wheelScaledTerm 100000000 937 = 106837 := by
      rw [wheelScaledTerm_of_factors _ _ [937] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h938 : wheelScaledTerm 100000000 938 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h939 : wheelScaledTerm 100000000 939 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h940 : wheelScaledTerm 100000000 940 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h941 : wheelScaledTerm 100000000 941 = 106382 := by
      rw [wheelScaledTerm_of_factors _ _ [941] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h942 : wheelScaledTerm 100000000 942 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h943 : wheelScaledTerm 100000000 943 = 113636 := by
      rw [wheelScaledTerm_of_factors _ _ [23,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h944 : wheelScaledTerm 100000000 944 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h945 : wheelScaledTerm 100000000 945 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h946 : wheelScaledTerm 100000000 946 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h947 : wheelScaledTerm 100000000 947 = 105708 := by
      rw [wheelScaledTerm_of_factors _ _ [947] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h948 : wheelScaledTerm 100000000 948 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h949 : wheelScaledTerm 100000000 949 = 115740 := by
      rw [wheelScaledTerm_of_factors _ _ [13,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h950 : wheelScaledTerm 100000000 950 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h951 : wheelScaledTerm 100000000 951 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h952 : wheelScaledTerm 100000000 952 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h953 : wheelScaledTerm 100000000 953 = 105042 := by
      rw [wheelScaledTerm_of_factors _ _ [953] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h954 : wheelScaledTerm 100000000 954 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h955 : wheelScaledTerm 100000000 955 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h956 : wheelScaledTerm 100000000 956 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h957 : wheelScaledTerm 100000000 957 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h958 : wheelScaledTerm 100000000 958 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h959 : wheelScaledTerm 100000000 959 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 896 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 896 1 = 0 := wheelScaledBlock_step b0 h897
    have b2 : wheelScaledBlock 100000000 896 2 = 0 := wheelScaledBlock_step b1 h898
    have b3 : wheelScaledBlock 100000000 896 3 = 119047 := wheelScaledBlock_step b2 h899
    have b4 : wheelScaledBlock 100000000 896 4 = 119047 := wheelScaledBlock_step b3 h900
    have b5 : wheelScaledBlock 100000000 896 5 = 239239 := wheelScaledBlock_step b4 h901
    have b6 : wheelScaledBlock 100000000 896 6 = 239239 := wheelScaledBlock_step b5 h902
    have b7 : wheelScaledBlock 100000000 896 7 = 239239 := wheelScaledBlock_step b6 h903
    have b8 : wheelScaledBlock 100000000 896 8 = 239239 := wheelScaledBlock_step b7 h904
    have b9 : wheelScaledBlock 100000000 896 9 = 239239 := wheelScaledBlock_step b8 h905
    have b10 : wheelScaledBlock 100000000 896 10 = 239239 := wheelScaledBlock_step b9 h906
    have b11 : wheelScaledBlock 100000000 896 11 = 349614 := wheelScaledBlock_step b10 h907
    have b12 : wheelScaledBlock 100000000 896 12 = 349614 := wheelScaledBlock_step b11 h908
    have b13 : wheelScaledBlock 100000000 896 13 = 349614 := wheelScaledBlock_step b12 h909
    have b14 : wheelScaledBlock 100000000 896 14 = 349614 := wheelScaledBlock_step b13 h910
    have b15 : wheelScaledBlock 100000000 896 15 = 459504 := wheelScaledBlock_step b14 h911
    have b16 : wheelScaledBlock 100000000 896 16 = 459504 := wheelScaledBlock_step b15 h912
    have b17 : wheelScaledBlock 100000000 896 17 = 581455 := wheelScaledBlock_step b16 h913
    have b18 : wheelScaledBlock 100000000 896 18 = 581455 := wheelScaledBlock_step b17 h914
    have b19 : wheelScaledBlock 100000000 896 19 = 581455 := wheelScaledBlock_step b18 h915
    have b20 : wheelScaledBlock 100000000 896 20 = 581455 := wheelScaledBlock_step b19 h916
    have b21 : wheelScaledBlock 100000000 896 21 = 581455 := wheelScaledBlock_step b20 h917
    have b22 : wheelScaledBlock 100000000 896 22 = 581455 := wheelScaledBlock_step b21 h918
    have b23 : wheelScaledBlock 100000000 896 23 = 690387 := wheelScaledBlock_step b22 h919
    have b24 : wheelScaledBlock 100000000 896 24 = 690387 := wheelScaledBlock_step b23 h920
    have b25 : wheelScaledBlock 100000000 896 25 = 690387 := wheelScaledBlock_step b24 h921
    have b26 : wheelScaledBlock 100000000 896 26 = 690387 := wheelScaledBlock_step b25 h922
    have b27 : wheelScaledBlock 100000000 896 27 = 809434 := wheelScaledBlock_step b26 h923
    have b28 : wheelScaledBlock 100000000 896 28 = 809434 := wheelScaledBlock_step b27 h924
    have b29 : wheelScaledBlock 100000000 896 29 = 809434 := wheelScaledBlock_step b28 h925
    have b30 : wheelScaledBlock 100000000 896 30 = 809434 := wheelScaledBlock_step b29 h926
    have b31 : wheelScaledBlock 100000000 896 31 = 809434 := wheelScaledBlock_step b30 h927
    have b32 : wheelScaledBlock 100000000 896 32 = 809434 := wheelScaledBlock_step b31 h928
    have b33 : wheelScaledBlock 100000000 896 33 = 917192 := wheelScaledBlock_step b32 h929
    have b34 : wheelScaledBlock 100000000 896 34 = 917192 := wheelScaledBlock_step b33 h930
    have b35 : wheelScaledBlock 100000000 896 35 = 917192 := wheelScaledBlock_step b34 h931
    have b36 : wheelScaledBlock 100000000 896 36 = 917192 := wheelScaledBlock_step b35 h932
    have b37 : wheelScaledBlock 100000000 896 37 = 917192 := wheelScaledBlock_step b36 h933
    have b38 : wheelScaledBlock 100000000 896 38 = 917192 := wheelScaledBlock_step b37 h934
    have b39 : wheelScaledBlock 100000000 896 39 = 917192 := wheelScaledBlock_step b38 h935
    have b40 : wheelScaledBlock 100000000 896 40 = 917192 := wheelScaledBlock_step b39 h936
    have b41 : wheelScaledBlock 100000000 896 41 = 1024029 := wheelScaledBlock_step b40 h937
    have b42 : wheelScaledBlock 100000000 896 42 = 1024029 := wheelScaledBlock_step b41 h938
    have b43 : wheelScaledBlock 100000000 896 43 = 1024029 := wheelScaledBlock_step b42 h939
    have b44 : wheelScaledBlock 100000000 896 44 = 1024029 := wheelScaledBlock_step b43 h940
    have b45 : wheelScaledBlock 100000000 896 45 = 1130411 := wheelScaledBlock_step b44 h941
    have b46 : wheelScaledBlock 100000000 896 46 = 1130411 := wheelScaledBlock_step b45 h942
    have b47 : wheelScaledBlock 100000000 896 47 = 1244047 := wheelScaledBlock_step b46 h943
    have b48 : wheelScaledBlock 100000000 896 48 = 1244047 := wheelScaledBlock_step b47 h944
    have b49 : wheelScaledBlock 100000000 896 49 = 1244047 := wheelScaledBlock_step b48 h945
    have b50 : wheelScaledBlock 100000000 896 50 = 1244047 := wheelScaledBlock_step b49 h946
    have b51 : wheelScaledBlock 100000000 896 51 = 1349755 := wheelScaledBlock_step b50 h947
    have b52 : wheelScaledBlock 100000000 896 52 = 1349755 := wheelScaledBlock_step b51 h948
    have b53 : wheelScaledBlock 100000000 896 53 = 1465495 := wheelScaledBlock_step b52 h949
    have b54 : wheelScaledBlock 100000000 896 54 = 1465495 := wheelScaledBlock_step b53 h950
    have b55 : wheelScaledBlock 100000000 896 55 = 1465495 := wheelScaledBlock_step b54 h951
    have b56 : wheelScaledBlock 100000000 896 56 = 1465495 := wheelScaledBlock_step b55 h952
    have b57 : wheelScaledBlock 100000000 896 57 = 1570537 := wheelScaledBlock_step b56 h953
    have b58 : wheelScaledBlock 100000000 896 58 = 1570537 := wheelScaledBlock_step b57 h954
    have b59 : wheelScaledBlock 100000000 896 59 = 1570537 := wheelScaledBlock_step b58 h955
    have b60 : wheelScaledBlock 100000000 896 60 = 1570537 := wheelScaledBlock_step b59 h956
    have b61 : wheelScaledBlock 100000000 896 61 = 1570537 := wheelScaledBlock_step b60 h957
    have b62 : wheelScaledBlock 100000000 896 62 = 1570537 := wheelScaledBlock_step b61 h958
    have b63 : wheelScaledBlock 100000000 896 63 = 1570537 := wheelScaledBlock_step b62 h959
    exact b63
  ·
    have h960 : wheelScaledTerm 100000000 960 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 959 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 959 1 = 0 := wheelScaledBlock_step b0 h960
    exact b1
  ·
    have h961 : wheelScaledTerm 100000000 961 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [31,31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h962 : wheelScaledTerm 100000000 962 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h963 : wheelScaledTerm 100000000 963 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h964 : wheelScaledTerm 100000000 964 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h965 : wheelScaledTerm 100000000 965 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h966 : wheelScaledTerm 100000000 966 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h967 : wheelScaledTerm 100000000 967 = 103519 := by
      rw [wheelScaledTerm_of_factors _ _ [967] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h968 : wheelScaledTerm 100000000 968 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h969 : wheelScaledTerm 100000000 969 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h970 : wheelScaledTerm 100000000 970 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h971 : wheelScaledTerm 100000000 971 = 103092 := by
      rw [wheelScaledTerm_of_factors _ _ [971] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h972 : wheelScaledTerm 100000000 972 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h973 : wheelScaledTerm 100000000 973 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h974 : wheelScaledTerm 100000000 974 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h975 : wheelScaledTerm 100000000 975 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h976 : wheelScaledTerm 100000000 976 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h977 : wheelScaledTerm 100000000 977 = 102459 := by
      rw [wheelScaledTerm_of_factors _ _ [977] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h978 : wheelScaledTerm 100000000 978 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h979 : wheelScaledTerm 100000000 979 = 113636 := by
      rw [wheelScaledTerm_of_factors _ _ [11,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h980 : wheelScaledTerm 100000000 980 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h981 : wheelScaledTerm 100000000 981 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h982 : wheelScaledTerm 100000000 982 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h983 : wheelScaledTerm 100000000 983 = 101832 := by
      rw [wheelScaledTerm_of_factors _ _ [983] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h984 : wheelScaledTerm 100000000 984 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h985 : wheelScaledTerm 100000000 985 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h986 : wheelScaledTerm 100000000 986 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h987 : wheelScaledTerm 100000000 987 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h988 : wheelScaledTerm 100000000 988 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h989 : wheelScaledTerm 100000000 989 = 108225 := by
      rw [wheelScaledTerm_of_factors _ _ [23,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h990 : wheelScaledTerm 100000000 990 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h991 : wheelScaledTerm 100000000 991 = 101010 := by
      rw [wheelScaledTerm_of_factors _ _ [991] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h992 : wheelScaledTerm 100000000 992 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h993 : wheelScaledTerm 100000000 993 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h994 : wheelScaledTerm 100000000 994 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h995 : wheelScaledTerm 100000000 995 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h996 : wheelScaledTerm 100000000 996 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h997 : wheelScaledTerm 100000000 997 = 100401 := by
      rw [wheelScaledTerm_of_factors _ _ [997] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h998 : wheelScaledTerm 100000000 998 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h999 : wheelScaledTerm 100000000 999 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1000 : wheelScaledTerm 100000000 1000 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1001 : wheelScaledTerm 100000000 1001 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1002 : wheelScaledTerm 100000000 1002 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1003 : wheelScaledTerm 100000000 1003 = 107758 := by
      rw [wheelScaledTerm_of_factors _ _ [17,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1004 : wheelScaledTerm 100000000 1004 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1005 : wheelScaledTerm 100000000 1005 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1006 : wheelScaledTerm 100000000 1006 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1007 : wheelScaledTerm 100000000 1007 = 106837 := by
      rw [wheelScaledTerm_of_factors _ _ [19,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1008 : wheelScaledTerm 100000000 1008 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1009 : wheelScaledTerm 100000000 1009 = 99206 := by
      rw [wheelScaledTerm_of_factors _ _ [1009] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1010 : wheelScaledTerm 100000000 1010 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1011 : wheelScaledTerm 100000000 1011 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1012 : wheelScaledTerm 100000000 1012 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1013 : wheelScaledTerm 100000000 1013 = 98814 := by
      rw [wheelScaledTerm_of_factors _ _ [1013] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1014 : wheelScaledTerm 100000000 1014 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1015 : wheelScaledTerm 100000000 1015 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1016 : wheelScaledTerm 100000000 1016 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1017 : wheelScaledTerm 100000000 1017 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1018 : wheelScaledTerm 100000000 1018 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1019 : wheelScaledTerm 100000000 1019 = 98231 := by
      rw [wheelScaledTerm_of_factors _ _ [1019] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1020 : wheelScaledTerm 100000000 1020 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1021 : wheelScaledTerm 100000000 1021 = 98039 := by
      rw [wheelScaledTerm_of_factors _ _ [1021] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1022 : wheelScaledTerm 100000000 1022 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1023 : wheelScaledTerm 100000000 1023 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1024 : wheelScaledTerm 100000000 1024 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 960 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 960 1 = 0 := wheelScaledBlock_step b0 h961
    have b2 : wheelScaledBlock 100000000 960 2 = 0 := wheelScaledBlock_step b1 h962
    have b3 : wheelScaledBlock 100000000 960 3 = 0 := wheelScaledBlock_step b2 h963
    have b4 : wheelScaledBlock 100000000 960 4 = 0 := wheelScaledBlock_step b3 h964
    have b5 : wheelScaledBlock 100000000 960 5 = 0 := wheelScaledBlock_step b4 h965
    have b6 : wheelScaledBlock 100000000 960 6 = 0 := wheelScaledBlock_step b5 h966
    have b7 : wheelScaledBlock 100000000 960 7 = 103519 := wheelScaledBlock_step b6 h967
    have b8 : wheelScaledBlock 100000000 960 8 = 103519 := wheelScaledBlock_step b7 h968
    have b9 : wheelScaledBlock 100000000 960 9 = 103519 := wheelScaledBlock_step b8 h969
    have b10 : wheelScaledBlock 100000000 960 10 = 103519 := wheelScaledBlock_step b9 h970
    have b11 : wheelScaledBlock 100000000 960 11 = 206611 := wheelScaledBlock_step b10 h971
    have b12 : wheelScaledBlock 100000000 960 12 = 206611 := wheelScaledBlock_step b11 h972
    have b13 : wheelScaledBlock 100000000 960 13 = 206611 := wheelScaledBlock_step b12 h973
    have b14 : wheelScaledBlock 100000000 960 14 = 206611 := wheelScaledBlock_step b13 h974
    have b15 : wheelScaledBlock 100000000 960 15 = 206611 := wheelScaledBlock_step b14 h975
    have b16 : wheelScaledBlock 100000000 960 16 = 206611 := wheelScaledBlock_step b15 h976
    have b17 : wheelScaledBlock 100000000 960 17 = 309070 := wheelScaledBlock_step b16 h977
    have b18 : wheelScaledBlock 100000000 960 18 = 309070 := wheelScaledBlock_step b17 h978
    have b19 : wheelScaledBlock 100000000 960 19 = 422706 := wheelScaledBlock_step b18 h979
    have b20 : wheelScaledBlock 100000000 960 20 = 422706 := wheelScaledBlock_step b19 h980
    have b21 : wheelScaledBlock 100000000 960 21 = 422706 := wheelScaledBlock_step b20 h981
    have b22 : wheelScaledBlock 100000000 960 22 = 422706 := wheelScaledBlock_step b21 h982
    have b23 : wheelScaledBlock 100000000 960 23 = 524538 := wheelScaledBlock_step b22 h983
    have b24 : wheelScaledBlock 100000000 960 24 = 524538 := wheelScaledBlock_step b23 h984
    have b25 : wheelScaledBlock 100000000 960 25 = 524538 := wheelScaledBlock_step b24 h985
    have b26 : wheelScaledBlock 100000000 960 26 = 524538 := wheelScaledBlock_step b25 h986
    have b27 : wheelScaledBlock 100000000 960 27 = 524538 := wheelScaledBlock_step b26 h987
    have b28 : wheelScaledBlock 100000000 960 28 = 524538 := wheelScaledBlock_step b27 h988
    have b29 : wheelScaledBlock 100000000 960 29 = 632763 := wheelScaledBlock_step b28 h989
    have b30 : wheelScaledBlock 100000000 960 30 = 632763 := wheelScaledBlock_step b29 h990
    have b31 : wheelScaledBlock 100000000 960 31 = 733773 := wheelScaledBlock_step b30 h991
    have b32 : wheelScaledBlock 100000000 960 32 = 733773 := wheelScaledBlock_step b31 h992
    have b33 : wheelScaledBlock 100000000 960 33 = 733773 := wheelScaledBlock_step b32 h993
    have b34 : wheelScaledBlock 100000000 960 34 = 733773 := wheelScaledBlock_step b33 h994
    have b35 : wheelScaledBlock 100000000 960 35 = 733773 := wheelScaledBlock_step b34 h995
    have b36 : wheelScaledBlock 100000000 960 36 = 733773 := wheelScaledBlock_step b35 h996
    have b37 : wheelScaledBlock 100000000 960 37 = 834174 := wheelScaledBlock_step b36 h997
    have b38 : wheelScaledBlock 100000000 960 38 = 834174 := wheelScaledBlock_step b37 h998
    have b39 : wheelScaledBlock 100000000 960 39 = 834174 := wheelScaledBlock_step b38 h999
    have b40 : wheelScaledBlock 100000000 960 40 = 834174 := wheelScaledBlock_step b39 h1000
    have b41 : wheelScaledBlock 100000000 960 41 = 834174 := wheelScaledBlock_step b40 h1001
    have b42 : wheelScaledBlock 100000000 960 42 = 834174 := wheelScaledBlock_step b41 h1002
    have b43 : wheelScaledBlock 100000000 960 43 = 941932 := wheelScaledBlock_step b42 h1003
    have b44 : wheelScaledBlock 100000000 960 44 = 941932 := wheelScaledBlock_step b43 h1004
    have b45 : wheelScaledBlock 100000000 960 45 = 941932 := wheelScaledBlock_step b44 h1005
    have b46 : wheelScaledBlock 100000000 960 46 = 941932 := wheelScaledBlock_step b45 h1006
    have b47 : wheelScaledBlock 100000000 960 47 = 1048769 := wheelScaledBlock_step b46 h1007
    have b48 : wheelScaledBlock 100000000 960 48 = 1048769 := wheelScaledBlock_step b47 h1008
    have b49 : wheelScaledBlock 100000000 960 49 = 1147975 := wheelScaledBlock_step b48 h1009
    have b50 : wheelScaledBlock 100000000 960 50 = 1147975 := wheelScaledBlock_step b49 h1010
    have b51 : wheelScaledBlock 100000000 960 51 = 1147975 := wheelScaledBlock_step b50 h1011
    have b52 : wheelScaledBlock 100000000 960 52 = 1147975 := wheelScaledBlock_step b51 h1012
    have b53 : wheelScaledBlock 100000000 960 53 = 1246789 := wheelScaledBlock_step b52 h1013
    have b54 : wheelScaledBlock 100000000 960 54 = 1246789 := wheelScaledBlock_step b53 h1014
    have b55 : wheelScaledBlock 100000000 960 55 = 1246789 := wheelScaledBlock_step b54 h1015
    have b56 : wheelScaledBlock 100000000 960 56 = 1246789 := wheelScaledBlock_step b55 h1016
    have b57 : wheelScaledBlock 100000000 960 57 = 1246789 := wheelScaledBlock_step b56 h1017
    have b58 : wheelScaledBlock 100000000 960 58 = 1246789 := wheelScaledBlock_step b57 h1018
    have b59 : wheelScaledBlock 100000000 960 59 = 1345020 := wheelScaledBlock_step b58 h1019
    have b60 : wheelScaledBlock 100000000 960 60 = 1345020 := wheelScaledBlock_step b59 h1020
    have b61 : wheelScaledBlock 100000000 960 61 = 1443059 := wheelScaledBlock_step b60 h1021
    have b62 : wheelScaledBlock 100000000 960 62 = 1443059 := wheelScaledBlock_step b61 h1022
    have b63 : wheelScaledBlock 100000000 960 63 = 1443059 := wheelScaledBlock_step b62 h1023
    have b64 : wheelScaledBlock 100000000 960 64 = 1443059 := wheelScaledBlock_step b63 h1024
    exact b64

end Subcubic.Wheel210.Finite
