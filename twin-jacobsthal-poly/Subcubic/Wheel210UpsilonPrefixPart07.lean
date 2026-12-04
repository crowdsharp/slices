import Subcubic.Wheel210UpsilonPrefixPart05

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_07 :
    wheelUpsilonUpperBlock 100000000 896 32 = 774697867 ∧
    wheelUpsilonUpperBlock 100000000 928 32 = 735516325 ∧
    wheelUpsilonUpperBlock 100000000 960 32 = 738036820 ∧
    wheelUpsilonUpperBlock 100000000 992 32 = 732753316 ∧
    wheelUpsilonUpperBlock 100000000 1024 26 = 636679614 ∧
    wheelUpsilonUpperBlock 100000000 1050 6 = 100190477 ∧
    wheelUpsilonUpperBlock 100000000 1056 32 = 869689862 ∧
    wheelUpsilonUpperBlock 100000000 1088 32 = 723490328 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h897 : wheelUpsilonUpperTerm 100000000 897 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h898 : wheelUpsilonUpperTerm 100000000 898 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h899 : wheelUpsilonUpperTerm 100000000 899 = 114285715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h900 : wheelUpsilonUpperTerm 100000000 900 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h901 : wheelUpsilonUpperTerm 100000000 901 = 116826924 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h902 : wheelUpsilonUpperTerm 100000000 902 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h903 : wheelUpsilonUpperTerm 100000000 903 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h904 : wheelUpsilonUpperTerm 100000000 904 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h905 : wheelUpsilonUpperTerm 100000000 905 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h906 : wheelUpsilonUpperTerm 100000000 906 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h907 : wheelUpsilonUpperTerm 100000000 907 = 100220751 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h908 : wheelUpsilonUpperTerm 100000000 908 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h909 : wheelUpsilonUpperTerm 100000000 909 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h910 : wheelUpsilonUpperTerm 100000000 910 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h911 : wheelUpsilonUpperTerm 100000000 911 = 100219781 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [911] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h912 : wheelUpsilonUpperTerm 100000000 912 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h913 : wheelUpsilonUpperTerm 100000000 913 = 122926830 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h914 : wheelUpsilonUpperTerm 100000000 914 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h915 : wheelUpsilonUpperTerm 100000000 915 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h916 : wheelUpsilonUpperTerm 100000000 916 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h917 : wheelUpsilonUpperTerm 100000000 917 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h918 : wheelUpsilonUpperTerm 100000000 918 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h919 : wheelUpsilonUpperTerm 100000000 919 = 100217865 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [919] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h920 : wheelUpsilonUpperTerm 100000000 920 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h921 : wheelUpsilonUpperTerm 100000000 921 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h922 : wheelUpsilonUpperTerm 100000000 922 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h923 : wheelUpsilonUpperTerm 100000000 923 = 120000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h924 : wheelUpsilonUpperTerm 100000000 924 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h925 : wheelUpsilonUpperTerm 100000000 925 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h926 : wheelUpsilonUpperTerm 100000000 926 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h927 : wheelUpsilonUpperTerm 100000000 927 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h928 : wheelUpsilonUpperTerm 100000000 928 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 896 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 896 1 = 0 := wheelUpsilonUpperBlock_step b0 h897
    have b2 : wheelUpsilonUpperBlock 100000000 896 2 = 0 := wheelUpsilonUpperBlock_step b1 h898
    have b3 : wheelUpsilonUpperBlock 100000000 896 3 = 114285715 := wheelUpsilonUpperBlock_step b2 h899
    have b4 : wheelUpsilonUpperBlock 100000000 896 4 = 114285715 := wheelUpsilonUpperBlock_step b3 h900
    have b5 : wheelUpsilonUpperBlock 100000000 896 5 = 231112639 := wheelUpsilonUpperBlock_step b4 h901
    have b6 : wheelUpsilonUpperBlock 100000000 896 6 = 231112639 := wheelUpsilonUpperBlock_step b5 h902
    have b7 : wheelUpsilonUpperBlock 100000000 896 7 = 231112639 := wheelUpsilonUpperBlock_step b6 h903
    have b8 : wheelUpsilonUpperBlock 100000000 896 8 = 231112639 := wheelUpsilonUpperBlock_step b7 h904
    have b9 : wheelUpsilonUpperBlock 100000000 896 9 = 231112639 := wheelUpsilonUpperBlock_step b8 h905
    have b10 : wheelUpsilonUpperBlock 100000000 896 10 = 231112639 := wheelUpsilonUpperBlock_step b9 h906
    have b11 : wheelUpsilonUpperBlock 100000000 896 11 = 331333390 := wheelUpsilonUpperBlock_step b10 h907
    have b12 : wheelUpsilonUpperBlock 100000000 896 12 = 331333390 := wheelUpsilonUpperBlock_step b11 h908
    have b13 : wheelUpsilonUpperBlock 100000000 896 13 = 331333390 := wheelUpsilonUpperBlock_step b12 h909
    have b14 : wheelUpsilonUpperBlock 100000000 896 14 = 331333390 := wheelUpsilonUpperBlock_step b13 h910
    have b15 : wheelUpsilonUpperBlock 100000000 896 15 = 431553171 := wheelUpsilonUpperBlock_step b14 h911
    have b16 : wheelUpsilonUpperBlock 100000000 896 16 = 431553171 := wheelUpsilonUpperBlock_step b15 h912
    have b17 : wheelUpsilonUpperBlock 100000000 896 17 = 554480001 := wheelUpsilonUpperBlock_step b16 h913
    have b18 : wheelUpsilonUpperBlock 100000000 896 18 = 554480001 := wheelUpsilonUpperBlock_step b17 h914
    have b19 : wheelUpsilonUpperBlock 100000000 896 19 = 554480001 := wheelUpsilonUpperBlock_step b18 h915
    have b20 : wheelUpsilonUpperBlock 100000000 896 20 = 554480001 := wheelUpsilonUpperBlock_step b19 h916
    have b21 : wheelUpsilonUpperBlock 100000000 896 21 = 554480001 := wheelUpsilonUpperBlock_step b20 h917
    have b22 : wheelUpsilonUpperBlock 100000000 896 22 = 554480001 := wheelUpsilonUpperBlock_step b21 h918
    have b23 : wheelUpsilonUpperBlock 100000000 896 23 = 654697866 := wheelUpsilonUpperBlock_step b22 h919
    have b24 : wheelUpsilonUpperBlock 100000000 896 24 = 654697866 := wheelUpsilonUpperBlock_step b23 h920
    have b25 : wheelUpsilonUpperBlock 100000000 896 25 = 654697866 := wheelUpsilonUpperBlock_step b24 h921
    have b26 : wheelUpsilonUpperBlock 100000000 896 26 = 654697866 := wheelUpsilonUpperBlock_step b25 h922
    have b27 : wheelUpsilonUpperBlock 100000000 896 27 = 774697867 := wheelUpsilonUpperBlock_step b26 h923
    have b28 : wheelUpsilonUpperBlock 100000000 896 28 = 774697867 := wheelUpsilonUpperBlock_step b27 h924
    have b29 : wheelUpsilonUpperBlock 100000000 896 29 = 774697867 := wheelUpsilonUpperBlock_step b28 h925
    have b30 : wheelUpsilonUpperBlock 100000000 896 30 = 774697867 := wheelUpsilonUpperBlock_step b29 h926
    have b31 : wheelUpsilonUpperBlock 100000000 896 31 = 774697867 := wheelUpsilonUpperBlock_step b30 h927
    have b32 : wheelUpsilonUpperBlock 100000000 896 32 = 774697867 := wheelUpsilonUpperBlock_step b31 h928
    exact b32
  ·
    have h929 : wheelUpsilonUpperTerm 100000000 929 = 100215518 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [929] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h930 : wheelUpsilonUpperTerm 100000000 930 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h931 : wheelUpsilonUpperTerm 100000000 931 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h932 : wheelUpsilonUpperTerm 100000000 932 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h933 : wheelUpsilonUpperTerm 100000000 933 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h934 : wheelUpsilonUpperTerm 100000000 934 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h935 : wheelUpsilonUpperTerm 100000000 935 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h936 : wheelUpsilonUpperTerm 100000000 936 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h937 : wheelUpsilonUpperTerm 100000000 937 = 100213676 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [937] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h938 : wheelUpsilonUpperTerm 100000000 938 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h939 : wheelUpsilonUpperTerm 100000000 939 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h940 : wheelUpsilonUpperTerm 100000000 940 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h941 : wheelUpsilonUpperTerm 100000000 941 = 100212766 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [941] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h942 : wheelUpsilonUpperTerm 100000000 942 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h943 : wheelUpsilonUpperTerm 100000000 943 = 114545455 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h944 : wheelUpsilonUpperTerm 100000000 944 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h945 : wheelUpsilonUpperTerm 100000000 945 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h946 : wheelUpsilonUpperTerm 100000000 946 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h947 : wheelUpsilonUpperTerm 100000000 947 = 100211417 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [947] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h948 : wheelUpsilonUpperTerm 100000000 948 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h949 : wheelUpsilonUpperTerm 100000000 949 = 119907408 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h950 : wheelUpsilonUpperTerm 100000000 950 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h951 : wheelUpsilonUpperTerm 100000000 951 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h952 : wheelUpsilonUpperTerm 100000000 952 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h953 : wheelUpsilonUpperTerm 100000000 953 = 100210085 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h954 : wheelUpsilonUpperTerm 100000000 954 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h955 : wheelUpsilonUpperTerm 100000000 955 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h956 : wheelUpsilonUpperTerm 100000000 956 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h957 : wheelUpsilonUpperTerm 100000000 957 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h958 : wheelUpsilonUpperTerm 100000000 958 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h959 : wheelUpsilonUpperTerm 100000000 959 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h960 : wheelUpsilonUpperTerm 100000000 960 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 928 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 928 1 = 100215518 := wheelUpsilonUpperBlock_step b0 h929
    have b2 : wheelUpsilonUpperBlock 100000000 928 2 = 100215518 := wheelUpsilonUpperBlock_step b1 h930
    have b3 : wheelUpsilonUpperBlock 100000000 928 3 = 100215518 := wheelUpsilonUpperBlock_step b2 h931
    have b4 : wheelUpsilonUpperBlock 100000000 928 4 = 100215518 := wheelUpsilonUpperBlock_step b3 h932
    have b5 : wheelUpsilonUpperBlock 100000000 928 5 = 100215518 := wheelUpsilonUpperBlock_step b4 h933
    have b6 : wheelUpsilonUpperBlock 100000000 928 6 = 100215518 := wheelUpsilonUpperBlock_step b5 h934
    have b7 : wheelUpsilonUpperBlock 100000000 928 7 = 100215518 := wheelUpsilonUpperBlock_step b6 h935
    have b8 : wheelUpsilonUpperBlock 100000000 928 8 = 100215518 := wheelUpsilonUpperBlock_step b7 h936
    have b9 : wheelUpsilonUpperBlock 100000000 928 9 = 200429194 := wheelUpsilonUpperBlock_step b8 h937
    have b10 : wheelUpsilonUpperBlock 100000000 928 10 = 200429194 := wheelUpsilonUpperBlock_step b9 h938
    have b11 : wheelUpsilonUpperBlock 100000000 928 11 = 200429194 := wheelUpsilonUpperBlock_step b10 h939
    have b12 : wheelUpsilonUpperBlock 100000000 928 12 = 200429194 := wheelUpsilonUpperBlock_step b11 h940
    have b13 : wheelUpsilonUpperBlock 100000000 928 13 = 300641960 := wheelUpsilonUpperBlock_step b12 h941
    have b14 : wheelUpsilonUpperBlock 100000000 928 14 = 300641960 := wheelUpsilonUpperBlock_step b13 h942
    have b15 : wheelUpsilonUpperBlock 100000000 928 15 = 415187415 := wheelUpsilonUpperBlock_step b14 h943
    have b16 : wheelUpsilonUpperBlock 100000000 928 16 = 415187415 := wheelUpsilonUpperBlock_step b15 h944
    have b17 : wheelUpsilonUpperBlock 100000000 928 17 = 415187415 := wheelUpsilonUpperBlock_step b16 h945
    have b18 : wheelUpsilonUpperBlock 100000000 928 18 = 415187415 := wheelUpsilonUpperBlock_step b17 h946
    have b19 : wheelUpsilonUpperBlock 100000000 928 19 = 515398832 := wheelUpsilonUpperBlock_step b18 h947
    have b20 : wheelUpsilonUpperBlock 100000000 928 20 = 515398832 := wheelUpsilonUpperBlock_step b19 h948
    have b21 : wheelUpsilonUpperBlock 100000000 928 21 = 635306240 := wheelUpsilonUpperBlock_step b20 h949
    have b22 : wheelUpsilonUpperBlock 100000000 928 22 = 635306240 := wheelUpsilonUpperBlock_step b21 h950
    have b23 : wheelUpsilonUpperBlock 100000000 928 23 = 635306240 := wheelUpsilonUpperBlock_step b22 h951
    have b24 : wheelUpsilonUpperBlock 100000000 928 24 = 635306240 := wheelUpsilonUpperBlock_step b23 h952
    have b25 : wheelUpsilonUpperBlock 100000000 928 25 = 735516325 := wheelUpsilonUpperBlock_step b24 h953
    have b26 : wheelUpsilonUpperBlock 100000000 928 26 = 735516325 := wheelUpsilonUpperBlock_step b25 h954
    have b27 : wheelUpsilonUpperBlock 100000000 928 27 = 735516325 := wheelUpsilonUpperBlock_step b26 h955
    have b28 : wheelUpsilonUpperBlock 100000000 928 28 = 735516325 := wheelUpsilonUpperBlock_step b27 h956
    have b29 : wheelUpsilonUpperBlock 100000000 928 29 = 735516325 := wheelUpsilonUpperBlock_step b28 h957
    have b30 : wheelUpsilonUpperBlock 100000000 928 30 = 735516325 := wheelUpsilonUpperBlock_step b29 h958
    have b31 : wheelUpsilonUpperBlock 100000000 928 31 = 735516325 := wheelUpsilonUpperBlock_step b30 h959
    have b32 : wheelUpsilonUpperBlock 100000000 928 32 = 735516325 := wheelUpsilonUpperBlock_step b31 h960
    exact b32
  ·
    have h961 : wheelUpsilonUpperTerm 100000000 961 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h962 : wheelUpsilonUpperTerm 100000000 962 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h963 : wheelUpsilonUpperTerm 100000000 963 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h964 : wheelUpsilonUpperTerm 100000000 964 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h965 : wheelUpsilonUpperTerm 100000000 965 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h966 : wheelUpsilonUpperTerm 100000000 966 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h967 : wheelUpsilonUpperTerm 100000000 967 = 100207040 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [967] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h968 : wheelUpsilonUpperTerm 100000000 968 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h969 : wheelUpsilonUpperTerm 100000000 969 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h970 : wheelUpsilonUpperTerm 100000000 970 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h971 : wheelUpsilonUpperTerm 100000000 971 = 100206186 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h972 : wheelUpsilonUpperTerm 100000000 972 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h973 : wheelUpsilonUpperTerm 100000000 973 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h974 : wheelUpsilonUpperTerm 100000000 974 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h975 : wheelUpsilonUpperTerm 100000000 975 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h976 : wheelUpsilonUpperTerm 100000000 976 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h977 : wheelUpsilonUpperTerm 100000000 977 = 100204919 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [977] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h978 : wheelUpsilonUpperTerm 100000000 978 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h979 : wheelUpsilonUpperTerm 100000000 979 = 122727273 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h980 : wheelUpsilonUpperTerm 100000000 980 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h981 : wheelUpsilonUpperTerm 100000000 981 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h982 : wheelUpsilonUpperTerm 100000000 982 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h983 : wheelUpsilonUpperTerm 100000000 983 = 100203666 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [983] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h984 : wheelUpsilonUpperTerm 100000000 984 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h985 : wheelUpsilonUpperTerm 100000000 985 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h986 : wheelUpsilonUpperTerm 100000000 986 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h987 : wheelUpsilonUpperTerm 100000000 987 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h988 : wheelUpsilonUpperTerm 100000000 988 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h989 : wheelUpsilonUpperTerm 100000000 989 = 114285715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h990 : wheelUpsilonUpperTerm 100000000 990 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h991 : wheelUpsilonUpperTerm 100000000 991 = 100202021 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [991] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h992 : wheelUpsilonUpperTerm 100000000 992 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 960 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 960 1 = 0 := wheelUpsilonUpperBlock_step b0 h961
    have b2 : wheelUpsilonUpperBlock 100000000 960 2 = 0 := wheelUpsilonUpperBlock_step b1 h962
    have b3 : wheelUpsilonUpperBlock 100000000 960 3 = 0 := wheelUpsilonUpperBlock_step b2 h963
    have b4 : wheelUpsilonUpperBlock 100000000 960 4 = 0 := wheelUpsilonUpperBlock_step b3 h964
    have b5 : wheelUpsilonUpperBlock 100000000 960 5 = 0 := wheelUpsilonUpperBlock_step b4 h965
    have b6 : wheelUpsilonUpperBlock 100000000 960 6 = 0 := wheelUpsilonUpperBlock_step b5 h966
    have b7 : wheelUpsilonUpperBlock 100000000 960 7 = 100207040 := wheelUpsilonUpperBlock_step b6 h967
    have b8 : wheelUpsilonUpperBlock 100000000 960 8 = 100207040 := wheelUpsilonUpperBlock_step b7 h968
    have b9 : wheelUpsilonUpperBlock 100000000 960 9 = 100207040 := wheelUpsilonUpperBlock_step b8 h969
    have b10 : wheelUpsilonUpperBlock 100000000 960 10 = 100207040 := wheelUpsilonUpperBlock_step b9 h970
    have b11 : wheelUpsilonUpperBlock 100000000 960 11 = 200413226 := wheelUpsilonUpperBlock_step b10 h971
    have b12 : wheelUpsilonUpperBlock 100000000 960 12 = 200413226 := wheelUpsilonUpperBlock_step b11 h972
    have b13 : wheelUpsilonUpperBlock 100000000 960 13 = 200413226 := wheelUpsilonUpperBlock_step b12 h973
    have b14 : wheelUpsilonUpperBlock 100000000 960 14 = 200413226 := wheelUpsilonUpperBlock_step b13 h974
    have b15 : wheelUpsilonUpperBlock 100000000 960 15 = 200413226 := wheelUpsilonUpperBlock_step b14 h975
    have b16 : wheelUpsilonUpperBlock 100000000 960 16 = 200413226 := wheelUpsilonUpperBlock_step b15 h976
    have b17 : wheelUpsilonUpperBlock 100000000 960 17 = 300618145 := wheelUpsilonUpperBlock_step b16 h977
    have b18 : wheelUpsilonUpperBlock 100000000 960 18 = 300618145 := wheelUpsilonUpperBlock_step b17 h978
    have b19 : wheelUpsilonUpperBlock 100000000 960 19 = 423345418 := wheelUpsilonUpperBlock_step b18 h979
    have b20 : wheelUpsilonUpperBlock 100000000 960 20 = 423345418 := wheelUpsilonUpperBlock_step b19 h980
    have b21 : wheelUpsilonUpperBlock 100000000 960 21 = 423345418 := wheelUpsilonUpperBlock_step b20 h981
    have b22 : wheelUpsilonUpperBlock 100000000 960 22 = 423345418 := wheelUpsilonUpperBlock_step b21 h982
    have b23 : wheelUpsilonUpperBlock 100000000 960 23 = 523549084 := wheelUpsilonUpperBlock_step b22 h983
    have b24 : wheelUpsilonUpperBlock 100000000 960 24 = 523549084 := wheelUpsilonUpperBlock_step b23 h984
    have b25 : wheelUpsilonUpperBlock 100000000 960 25 = 523549084 := wheelUpsilonUpperBlock_step b24 h985
    have b26 : wheelUpsilonUpperBlock 100000000 960 26 = 523549084 := wheelUpsilonUpperBlock_step b25 h986
    have b27 : wheelUpsilonUpperBlock 100000000 960 27 = 523549084 := wheelUpsilonUpperBlock_step b26 h987
    have b28 : wheelUpsilonUpperBlock 100000000 960 28 = 523549084 := wheelUpsilonUpperBlock_step b27 h988
    have b29 : wheelUpsilonUpperBlock 100000000 960 29 = 637834799 := wheelUpsilonUpperBlock_step b28 h989
    have b30 : wheelUpsilonUpperBlock 100000000 960 30 = 637834799 := wheelUpsilonUpperBlock_step b29 h990
    have b31 : wheelUpsilonUpperBlock 100000000 960 31 = 738036820 := wheelUpsilonUpperBlock_step b30 h991
    have b32 : wheelUpsilonUpperBlock 100000000 960 32 = 738036820 := wheelUpsilonUpperBlock_step b31 h992
    exact b32
  ·
    have h993 : wheelUpsilonUpperTerm 100000000 993 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h994 : wheelUpsilonUpperTerm 100000000 994 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h995 : wheelUpsilonUpperTerm 100000000 995 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h996 : wheelUpsilonUpperTerm 100000000 996 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h997 : wheelUpsilonUpperTerm 100000000 997 = 100200804 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h998 : wheelUpsilonUpperTerm 100000000 998 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h999 : wheelUpsilonUpperTerm 100000000 999 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1000 : wheelUpsilonUpperTerm 100000000 1000 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1001 : wheelUpsilonUpperTerm 100000000 1001 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1002 : wheelUpsilonUpperTerm 100000000 1002 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1003 : wheelUpsilonUpperTerm 100000000 1003 = 116379311 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1004 : wheelUpsilonUpperTerm 100000000 1004 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1005 : wheelUpsilonUpperTerm 100000000 1005 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1006 : wheelUpsilonUpperTerm 100000000 1006 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1007 : wheelUpsilonUpperTerm 100000000 1007 = 115384616 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1008 : wheelUpsilonUpperTerm 100000000 1008 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1009 : wheelUpsilonUpperTerm 100000000 1009 = 100198413 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1009] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1010 : wheelUpsilonUpperTerm 100000000 1010 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1011 : wheelUpsilonUpperTerm 100000000 1011 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1012 : wheelUpsilonUpperTerm 100000000 1012 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1013 : wheelUpsilonUpperTerm 100000000 1013 = 100197629 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1013] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1014 : wheelUpsilonUpperTerm 100000000 1014 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1015 : wheelUpsilonUpperTerm 100000000 1015 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1016 : wheelUpsilonUpperTerm 100000000 1016 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1017 : wheelUpsilonUpperTerm 100000000 1017 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1018 : wheelUpsilonUpperTerm 100000000 1018 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1019 : wheelUpsilonUpperTerm 100000000 1019 = 100196464 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1020 : wheelUpsilonUpperTerm 100000000 1020 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1021 : wheelUpsilonUpperTerm 100000000 1021 = 100196079 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1021] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1022 : wheelUpsilonUpperTerm 100000000 1022 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1023 : wheelUpsilonUpperTerm 100000000 1023 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1024 : wheelUpsilonUpperTerm 100000000 1024 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 992 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 992 1 = 0 := wheelUpsilonUpperBlock_step b0 h993
    have b2 : wheelUpsilonUpperBlock 100000000 992 2 = 0 := wheelUpsilonUpperBlock_step b1 h994
    have b3 : wheelUpsilonUpperBlock 100000000 992 3 = 0 := wheelUpsilonUpperBlock_step b2 h995
    have b4 : wheelUpsilonUpperBlock 100000000 992 4 = 0 := wheelUpsilonUpperBlock_step b3 h996
    have b5 : wheelUpsilonUpperBlock 100000000 992 5 = 100200804 := wheelUpsilonUpperBlock_step b4 h997
    have b6 : wheelUpsilonUpperBlock 100000000 992 6 = 100200804 := wheelUpsilonUpperBlock_step b5 h998
    have b7 : wheelUpsilonUpperBlock 100000000 992 7 = 100200804 := wheelUpsilonUpperBlock_step b6 h999
    have b8 : wheelUpsilonUpperBlock 100000000 992 8 = 100200804 := wheelUpsilonUpperBlock_step b7 h1000
    have b9 : wheelUpsilonUpperBlock 100000000 992 9 = 100200804 := wheelUpsilonUpperBlock_step b8 h1001
    have b10 : wheelUpsilonUpperBlock 100000000 992 10 = 100200804 := wheelUpsilonUpperBlock_step b9 h1002
    have b11 : wheelUpsilonUpperBlock 100000000 992 11 = 216580115 := wheelUpsilonUpperBlock_step b10 h1003
    have b12 : wheelUpsilonUpperBlock 100000000 992 12 = 216580115 := wheelUpsilonUpperBlock_step b11 h1004
    have b13 : wheelUpsilonUpperBlock 100000000 992 13 = 216580115 := wheelUpsilonUpperBlock_step b12 h1005
    have b14 : wheelUpsilonUpperBlock 100000000 992 14 = 216580115 := wheelUpsilonUpperBlock_step b13 h1006
    have b15 : wheelUpsilonUpperBlock 100000000 992 15 = 331964731 := wheelUpsilonUpperBlock_step b14 h1007
    have b16 : wheelUpsilonUpperBlock 100000000 992 16 = 331964731 := wheelUpsilonUpperBlock_step b15 h1008
    have b17 : wheelUpsilonUpperBlock 100000000 992 17 = 432163144 := wheelUpsilonUpperBlock_step b16 h1009
    have b18 : wheelUpsilonUpperBlock 100000000 992 18 = 432163144 := wheelUpsilonUpperBlock_step b17 h1010
    have b19 : wheelUpsilonUpperBlock 100000000 992 19 = 432163144 := wheelUpsilonUpperBlock_step b18 h1011
    have b20 : wheelUpsilonUpperBlock 100000000 992 20 = 432163144 := wheelUpsilonUpperBlock_step b19 h1012
    have b21 : wheelUpsilonUpperBlock 100000000 992 21 = 532360773 := wheelUpsilonUpperBlock_step b20 h1013
    have b22 : wheelUpsilonUpperBlock 100000000 992 22 = 532360773 := wheelUpsilonUpperBlock_step b21 h1014
    have b23 : wheelUpsilonUpperBlock 100000000 992 23 = 532360773 := wheelUpsilonUpperBlock_step b22 h1015
    have b24 : wheelUpsilonUpperBlock 100000000 992 24 = 532360773 := wheelUpsilonUpperBlock_step b23 h1016
    have b25 : wheelUpsilonUpperBlock 100000000 992 25 = 532360773 := wheelUpsilonUpperBlock_step b24 h1017
    have b26 : wheelUpsilonUpperBlock 100000000 992 26 = 532360773 := wheelUpsilonUpperBlock_step b25 h1018
    have b27 : wheelUpsilonUpperBlock 100000000 992 27 = 632557237 := wheelUpsilonUpperBlock_step b26 h1019
    have b28 : wheelUpsilonUpperBlock 100000000 992 28 = 632557237 := wheelUpsilonUpperBlock_step b27 h1020
    have b29 : wheelUpsilonUpperBlock 100000000 992 29 = 732753316 := wheelUpsilonUpperBlock_step b28 h1021
    have b30 : wheelUpsilonUpperBlock 100000000 992 30 = 732753316 := wheelUpsilonUpperBlock_step b29 h1022
    have b31 : wheelUpsilonUpperBlock 100000000 992 31 = 732753316 := wheelUpsilonUpperBlock_step b30 h1023
    have b32 : wheelUpsilonUpperBlock 100000000 992 32 = 732753316 := wheelUpsilonUpperBlock_step b31 h1024
    exact b32
  ·
    have h1025 : wheelUpsilonUpperTerm 100000000 1025 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1026 : wheelUpsilonUpperTerm 100000000 1026 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1027 : wheelUpsilonUpperTerm 100000000 1027 = 119658120 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1028 : wheelUpsilonUpperTerm 100000000 1028 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1029 : wheelUpsilonUpperTerm 100000000 1029 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1030 : wheelUpsilonUpperTerm 100000000 1030 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1031 : wheelUpsilonUpperTerm 100000000 1031 = 100194175 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1031] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1032 : wheelUpsilonUpperTerm 100000000 1032 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1033 : wheelUpsilonUpperTerm 100000000 1033 = 100193799 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1033] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1034 : wheelUpsilonUpperTerm 100000000 1034 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1035 : wheelUpsilonUpperTerm 100000000 1035 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1036 : wheelUpsilonUpperTerm 100000000 1036 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1037 : wheelUpsilonUpperTerm 100000000 1037 = 116250001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1038 : wheelUpsilonUpperTerm 100000000 1038 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1039 : wheelUpsilonUpperTerm 100000000 1039 = 100192679 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1040 : wheelUpsilonUpperTerm 100000000 1040 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1041 : wheelUpsilonUpperTerm 100000000 1041 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1042 : wheelUpsilonUpperTerm 100000000 1042 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1043 : wheelUpsilonUpperTerm 100000000 1043 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1044 : wheelUpsilonUpperTerm 100000000 1044 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1045 : wheelUpsilonUpperTerm 100000000 1045 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1046 : wheelUpsilonUpperTerm 100000000 1046 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1047 : wheelUpsilonUpperTerm 100000000 1047 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1048 : wheelUpsilonUpperTerm 100000000 1048 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1049 : wheelUpsilonUpperTerm 100000000 1049 = 100190840 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1050 : wheelUpsilonUpperTerm 100000000 1050 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1024 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1024 1 = 0 := wheelUpsilonUpperBlock_step b0 h1025
    have b2 : wheelUpsilonUpperBlock 100000000 1024 2 = 0 := wheelUpsilonUpperBlock_step b1 h1026
    have b3 : wheelUpsilonUpperBlock 100000000 1024 3 = 119658120 := wheelUpsilonUpperBlock_step b2 h1027
    have b4 : wheelUpsilonUpperBlock 100000000 1024 4 = 119658120 := wheelUpsilonUpperBlock_step b3 h1028
    have b5 : wheelUpsilonUpperBlock 100000000 1024 5 = 119658120 := wheelUpsilonUpperBlock_step b4 h1029
    have b6 : wheelUpsilonUpperBlock 100000000 1024 6 = 119658120 := wheelUpsilonUpperBlock_step b5 h1030
    have b7 : wheelUpsilonUpperBlock 100000000 1024 7 = 219852295 := wheelUpsilonUpperBlock_step b6 h1031
    have b8 : wheelUpsilonUpperBlock 100000000 1024 8 = 219852295 := wheelUpsilonUpperBlock_step b7 h1032
    have b9 : wheelUpsilonUpperBlock 100000000 1024 9 = 320046094 := wheelUpsilonUpperBlock_step b8 h1033
    have b10 : wheelUpsilonUpperBlock 100000000 1024 10 = 320046094 := wheelUpsilonUpperBlock_step b9 h1034
    have b11 : wheelUpsilonUpperBlock 100000000 1024 11 = 320046094 := wheelUpsilonUpperBlock_step b10 h1035
    have b12 : wheelUpsilonUpperBlock 100000000 1024 12 = 320046094 := wheelUpsilonUpperBlock_step b11 h1036
    have b13 : wheelUpsilonUpperBlock 100000000 1024 13 = 436296095 := wheelUpsilonUpperBlock_step b12 h1037
    have b14 : wheelUpsilonUpperBlock 100000000 1024 14 = 436296095 := wheelUpsilonUpperBlock_step b13 h1038
    have b15 : wheelUpsilonUpperBlock 100000000 1024 15 = 536488774 := wheelUpsilonUpperBlock_step b14 h1039
    have b16 : wheelUpsilonUpperBlock 100000000 1024 16 = 536488774 := wheelUpsilonUpperBlock_step b15 h1040
    have b17 : wheelUpsilonUpperBlock 100000000 1024 17 = 536488774 := wheelUpsilonUpperBlock_step b16 h1041
    have b18 : wheelUpsilonUpperBlock 100000000 1024 18 = 536488774 := wheelUpsilonUpperBlock_step b17 h1042
    have b19 : wheelUpsilonUpperBlock 100000000 1024 19 = 536488774 := wheelUpsilonUpperBlock_step b18 h1043
    have b20 : wheelUpsilonUpperBlock 100000000 1024 20 = 536488774 := wheelUpsilonUpperBlock_step b19 h1044
    have b21 : wheelUpsilonUpperBlock 100000000 1024 21 = 536488774 := wheelUpsilonUpperBlock_step b20 h1045
    have b22 : wheelUpsilonUpperBlock 100000000 1024 22 = 536488774 := wheelUpsilonUpperBlock_step b21 h1046
    have b23 : wheelUpsilonUpperBlock 100000000 1024 23 = 536488774 := wheelUpsilonUpperBlock_step b22 h1047
    have b24 : wheelUpsilonUpperBlock 100000000 1024 24 = 536488774 := wheelUpsilonUpperBlock_step b23 h1048
    have b25 : wheelUpsilonUpperBlock 100000000 1024 25 = 636679614 := wheelUpsilonUpperBlock_step b24 h1049
    have b26 : wheelUpsilonUpperBlock 100000000 1024 26 = 636679614 := wheelUpsilonUpperBlock_step b25 h1050
    exact b26
  ·
    have h1051 : wheelUpsilonUpperTerm 100000000 1051 = 100190477 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1051] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1052 : wheelUpsilonUpperTerm 100000000 1052 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1053 : wheelUpsilonUpperTerm 100000000 1053 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1054 : wheelUpsilonUpperTerm 100000000 1054 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1055 : wheelUpsilonUpperTerm 100000000 1055 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1056 : wheelUpsilonUpperTerm 100000000 1056 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1050 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1050 1 = 100190477 := wheelUpsilonUpperBlock_step b0 h1051
    have b2 : wheelUpsilonUpperBlock 100000000 1050 2 = 100190477 := wheelUpsilonUpperBlock_step b1 h1052
    have b3 : wheelUpsilonUpperBlock 100000000 1050 3 = 100190477 := wheelUpsilonUpperBlock_step b2 h1053
    have b4 : wheelUpsilonUpperBlock 100000000 1050 4 = 100190477 := wheelUpsilonUpperBlock_step b3 h1054
    have b5 : wheelUpsilonUpperBlock 100000000 1050 5 = 100190477 := wheelUpsilonUpperBlock_step b4 h1055
    have b6 : wheelUpsilonUpperBlock 100000000 1050 6 = 100190477 := wheelUpsilonUpperBlock_step b5 h1056
    exact b6
  ·
    have h1057 : wheelUpsilonUpperTerm 100000000 1057 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1058 : wheelUpsilonUpperTerm 100000000 1058 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1059 : wheelUpsilonUpperTerm 100000000 1059 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1060 : wheelUpsilonUpperTerm 100000000 1060 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1061 : wheelUpsilonUpperTerm 100000000 1061 = 100188680 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1062 : wheelUpsilonUpperTerm 100000000 1062 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1063 : wheelUpsilonUpperTerm 100000000 1063 = 100188324 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1064 : wheelUpsilonUpperTerm 100000000 1064 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1065 : wheelUpsilonUpperTerm 100000000 1065 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1066 : wheelUpsilonUpperTerm 100000000 1066 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1067 : wheelUpsilonUpperTerm 100000000 1067 = 122500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1068 : wheelUpsilonUpperTerm 100000000 1068 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1069 : wheelUpsilonUpperTerm 100000000 1069 = 100187266 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1070 : wheelUpsilonUpperTerm 100000000 1070 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1071 : wheelUpsilonUpperTerm 100000000 1071 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1072 : wheelUpsilonUpperTerm 100000000 1072 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1073 : wheelUpsilonUpperTerm 100000000 1073 = 113095239 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1074 : wheelUpsilonUpperTerm 100000000 1074 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1075 : wheelUpsilonUpperTerm 100000000 1075 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1076 : wheelUpsilonUpperTerm 100000000 1076 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1077 : wheelUpsilonUpperTerm 100000000 1077 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1078 : wheelUpsilonUpperTerm 100000000 1078 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1079 : wheelUpsilonUpperTerm 100000000 1079 = 119512196 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1080 : wheelUpsilonUpperTerm 100000000 1080 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1081 : wheelUpsilonUpperTerm 100000000 1081 = 113833993 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1082 : wheelUpsilonUpperTerm 100000000 1082 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1083 : wheelUpsilonUpperTerm 100000000 1083 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1084 : wheelUpsilonUpperTerm 100000000 1084 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1085 : wheelUpsilonUpperTerm 100000000 1085 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1086 : wheelUpsilonUpperTerm 100000000 1086 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1087 : wheelUpsilonUpperTerm 100000000 1087 = 100184163 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1088 : wheelUpsilonUpperTerm 100000000 1088 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1056 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1056 1 = 0 := wheelUpsilonUpperBlock_step b0 h1057
    have b2 : wheelUpsilonUpperBlock 100000000 1056 2 = 0 := wheelUpsilonUpperBlock_step b1 h1058
    have b3 : wheelUpsilonUpperBlock 100000000 1056 3 = 0 := wheelUpsilonUpperBlock_step b2 h1059
    have b4 : wheelUpsilonUpperBlock 100000000 1056 4 = 0 := wheelUpsilonUpperBlock_step b3 h1060
    have b5 : wheelUpsilonUpperBlock 100000000 1056 5 = 100188680 := wheelUpsilonUpperBlock_step b4 h1061
    have b6 : wheelUpsilonUpperBlock 100000000 1056 6 = 100188680 := wheelUpsilonUpperBlock_step b5 h1062
    have b7 : wheelUpsilonUpperBlock 100000000 1056 7 = 200377004 := wheelUpsilonUpperBlock_step b6 h1063
    have b8 : wheelUpsilonUpperBlock 100000000 1056 8 = 200377004 := wheelUpsilonUpperBlock_step b7 h1064
    have b9 : wheelUpsilonUpperBlock 100000000 1056 9 = 200377004 := wheelUpsilonUpperBlock_step b8 h1065
    have b10 : wheelUpsilonUpperBlock 100000000 1056 10 = 200377004 := wheelUpsilonUpperBlock_step b9 h1066
    have b11 : wheelUpsilonUpperBlock 100000000 1056 11 = 322877005 := wheelUpsilonUpperBlock_step b10 h1067
    have b12 : wheelUpsilonUpperBlock 100000000 1056 12 = 322877005 := wheelUpsilonUpperBlock_step b11 h1068
    have b13 : wheelUpsilonUpperBlock 100000000 1056 13 = 423064271 := wheelUpsilonUpperBlock_step b12 h1069
    have b14 : wheelUpsilonUpperBlock 100000000 1056 14 = 423064271 := wheelUpsilonUpperBlock_step b13 h1070
    have b15 : wheelUpsilonUpperBlock 100000000 1056 15 = 423064271 := wheelUpsilonUpperBlock_step b14 h1071
    have b16 : wheelUpsilonUpperBlock 100000000 1056 16 = 423064271 := wheelUpsilonUpperBlock_step b15 h1072
    have b17 : wheelUpsilonUpperBlock 100000000 1056 17 = 536159510 := wheelUpsilonUpperBlock_step b16 h1073
    have b18 : wheelUpsilonUpperBlock 100000000 1056 18 = 536159510 := wheelUpsilonUpperBlock_step b17 h1074
    have b19 : wheelUpsilonUpperBlock 100000000 1056 19 = 536159510 := wheelUpsilonUpperBlock_step b18 h1075
    have b20 : wheelUpsilonUpperBlock 100000000 1056 20 = 536159510 := wheelUpsilonUpperBlock_step b19 h1076
    have b21 : wheelUpsilonUpperBlock 100000000 1056 21 = 536159510 := wheelUpsilonUpperBlock_step b20 h1077
    have b22 : wheelUpsilonUpperBlock 100000000 1056 22 = 536159510 := wheelUpsilonUpperBlock_step b21 h1078
    have b23 : wheelUpsilonUpperBlock 100000000 1056 23 = 655671706 := wheelUpsilonUpperBlock_step b22 h1079
    have b24 : wheelUpsilonUpperBlock 100000000 1056 24 = 655671706 := wheelUpsilonUpperBlock_step b23 h1080
    have b25 : wheelUpsilonUpperBlock 100000000 1056 25 = 769505699 := wheelUpsilonUpperBlock_step b24 h1081
    have b26 : wheelUpsilonUpperBlock 100000000 1056 26 = 769505699 := wheelUpsilonUpperBlock_step b25 h1082
    have b27 : wheelUpsilonUpperBlock 100000000 1056 27 = 769505699 := wheelUpsilonUpperBlock_step b26 h1083
    have b28 : wheelUpsilonUpperBlock 100000000 1056 28 = 769505699 := wheelUpsilonUpperBlock_step b27 h1084
    have b29 : wheelUpsilonUpperBlock 100000000 1056 29 = 769505699 := wheelUpsilonUpperBlock_step b28 h1085
    have b30 : wheelUpsilonUpperBlock 100000000 1056 30 = 769505699 := wheelUpsilonUpperBlock_step b29 h1086
    have b31 : wheelUpsilonUpperBlock 100000000 1056 31 = 869689862 := wheelUpsilonUpperBlock_step b30 h1087
    have b32 : wheelUpsilonUpperBlock 100000000 1056 32 = 869689862 := wheelUpsilonUpperBlock_step b31 h1088
    exact b32
  ·
    have h1089 : wheelUpsilonUpperTerm 100000000 1089 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1090 : wheelUpsilonUpperTerm 100000000 1090 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1091 : wheelUpsilonUpperTerm 100000000 1091 = 100183487 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1091] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1092 : wheelUpsilonUpperTerm 100000000 1092 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1093 : wheelUpsilonUpperTerm 100000000 1093 = 100183151 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1093] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1094 : wheelUpsilonUpperTerm 100000000 1094 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1095 : wheelUpsilonUpperTerm 100000000 1095 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1096 : wheelUpsilonUpperTerm 100000000 1096 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1097 : wheelUpsilonUpperTerm 100000000 1097 = 100182482 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1097] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1098 : wheelUpsilonUpperTerm 100000000 1098 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1099 : wheelUpsilonUpperTerm 100000000 1099 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1100 : wheelUpsilonUpperTerm 100000000 1100 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1101 : wheelUpsilonUpperTerm 100000000 1101 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1102 : wheelUpsilonUpperTerm 100000000 1102 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1103 : wheelUpsilonUpperTerm 100000000 1103 = 100181489 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1104 : wheelUpsilonUpperTerm 100000000 1104 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1105 : wheelUpsilonUpperTerm 100000000 1105 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1106 : wheelUpsilonUpperTerm 100000000 1106 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1107 : wheelUpsilonUpperTerm 100000000 1107 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1108 : wheelUpsilonUpperTerm 100000000 1108 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1109 : wheelUpsilonUpperTerm 100000000 1109 = 100180506 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1110 : wheelUpsilonUpperTerm 100000000 1110 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1111 : wheelUpsilonUpperTerm 100000000 1111 = 122400001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1112 : wheelUpsilonUpperTerm 100000000 1112 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1113 : wheelUpsilonUpperTerm 100000000 1113 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1114 : wheelUpsilonUpperTerm 100000000 1114 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1115 : wheelUpsilonUpperTerm 100000000 1115 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1116 : wheelUpsilonUpperTerm 100000000 1116 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1117 : wheelUpsilonUpperTerm 100000000 1117 = 100179212 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1117] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1118 : wheelUpsilonUpperTerm 100000000 1118 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1119 : wheelUpsilonUpperTerm 100000000 1119 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1120 : wheelUpsilonUpperTerm 100000000 1120 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1088 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1088 1 = 0 := wheelUpsilonUpperBlock_step b0 h1089
    have b2 : wheelUpsilonUpperBlock 100000000 1088 2 = 0 := wheelUpsilonUpperBlock_step b1 h1090
    have b3 : wheelUpsilonUpperBlock 100000000 1088 3 = 100183487 := wheelUpsilonUpperBlock_step b2 h1091
    have b4 : wheelUpsilonUpperBlock 100000000 1088 4 = 100183487 := wheelUpsilonUpperBlock_step b3 h1092
    have b5 : wheelUpsilonUpperBlock 100000000 1088 5 = 200366638 := wheelUpsilonUpperBlock_step b4 h1093
    have b6 : wheelUpsilonUpperBlock 100000000 1088 6 = 200366638 := wheelUpsilonUpperBlock_step b5 h1094
    have b7 : wheelUpsilonUpperBlock 100000000 1088 7 = 200366638 := wheelUpsilonUpperBlock_step b6 h1095
    have b8 : wheelUpsilonUpperBlock 100000000 1088 8 = 200366638 := wheelUpsilonUpperBlock_step b7 h1096
    have b9 : wheelUpsilonUpperBlock 100000000 1088 9 = 300549120 := wheelUpsilonUpperBlock_step b8 h1097
    have b10 : wheelUpsilonUpperBlock 100000000 1088 10 = 300549120 := wheelUpsilonUpperBlock_step b9 h1098
    have b11 : wheelUpsilonUpperBlock 100000000 1088 11 = 300549120 := wheelUpsilonUpperBlock_step b10 h1099
    have b12 : wheelUpsilonUpperBlock 100000000 1088 12 = 300549120 := wheelUpsilonUpperBlock_step b11 h1100
    have b13 : wheelUpsilonUpperBlock 100000000 1088 13 = 300549120 := wheelUpsilonUpperBlock_step b12 h1101
    have b14 : wheelUpsilonUpperBlock 100000000 1088 14 = 300549120 := wheelUpsilonUpperBlock_step b13 h1102
    have b15 : wheelUpsilonUpperBlock 100000000 1088 15 = 400730609 := wheelUpsilonUpperBlock_step b14 h1103
    have b16 : wheelUpsilonUpperBlock 100000000 1088 16 = 400730609 := wheelUpsilonUpperBlock_step b15 h1104
    have b17 : wheelUpsilonUpperBlock 100000000 1088 17 = 400730609 := wheelUpsilonUpperBlock_step b16 h1105
    have b18 : wheelUpsilonUpperBlock 100000000 1088 18 = 400730609 := wheelUpsilonUpperBlock_step b17 h1106
    have b19 : wheelUpsilonUpperBlock 100000000 1088 19 = 400730609 := wheelUpsilonUpperBlock_step b18 h1107
    have b20 : wheelUpsilonUpperBlock 100000000 1088 20 = 400730609 := wheelUpsilonUpperBlock_step b19 h1108
    have b21 : wheelUpsilonUpperBlock 100000000 1088 21 = 500911115 := wheelUpsilonUpperBlock_step b20 h1109
    have b22 : wheelUpsilonUpperBlock 100000000 1088 22 = 500911115 := wheelUpsilonUpperBlock_step b21 h1110
    have b23 : wheelUpsilonUpperBlock 100000000 1088 23 = 623311116 := wheelUpsilonUpperBlock_step b22 h1111
    have b24 : wheelUpsilonUpperBlock 100000000 1088 24 = 623311116 := wheelUpsilonUpperBlock_step b23 h1112
    have b25 : wheelUpsilonUpperBlock 100000000 1088 25 = 623311116 := wheelUpsilonUpperBlock_step b24 h1113
    have b26 : wheelUpsilonUpperBlock 100000000 1088 26 = 623311116 := wheelUpsilonUpperBlock_step b25 h1114
    have b27 : wheelUpsilonUpperBlock 100000000 1088 27 = 623311116 := wheelUpsilonUpperBlock_step b26 h1115
    have b28 : wheelUpsilonUpperBlock 100000000 1088 28 = 623311116 := wheelUpsilonUpperBlock_step b27 h1116
    have b29 : wheelUpsilonUpperBlock 100000000 1088 29 = 723490328 := wheelUpsilonUpperBlock_step b28 h1117
    have b30 : wheelUpsilonUpperBlock 100000000 1088 30 = 723490328 := wheelUpsilonUpperBlock_step b29 h1118
    have b31 : wheelUpsilonUpperBlock 100000000 1088 31 = 723490328 := wheelUpsilonUpperBlock_step b30 h1119
    have b32 : wheelUpsilonUpperBlock 100000000 1088 32 = 723490328 := wheelUpsilonUpperBlock_step b31 h1120
    exact b32

end Subcubic.Wheel210.UpsilonFinite
