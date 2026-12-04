import Subcubic.UpsilonPrefixPart05

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_07 :
    upsilonUpperBlock 100000000 896 32 = 2106966876 ∧
    upsilonUpperBlock 100000000 928 32 = 2085870448 ∧
    upsilonUpperBlock 100000000 960 32 = 1704656506 ∧
    upsilonUpperBlock 100000000 992 12 = 755974056 ∧
    upsilonUpperBlock 100000000 1004 20 = 1496740304 ∧
    upsilonUpperBlock 100000000 1024 32 = 1625739296 ∧
    upsilonUpperBlock 100000000 1056 32 = 1928959420 ∧
    upsilonUpperBlock 100000000 1088 32 = 2194183994 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h897 : upsilonUpperTerm 100000000 897 = 254545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h898 : upsilonUpperTerm 100000000 898 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h899 : upsilonUpperTerm 100000000 899 = 114285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h900 : upsilonUpperTerm 100000000 900 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h901 : upsilonUpperTerm 100000000 901 = 116826924 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h902 : upsilonUpperTerm 100000000 902 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h903 : upsilonUpperTerm 100000000 903 = 279365080 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h904 : upsilonUpperTerm 100000000 904 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h905 : upsilonUpperTerm 100000000 905 = 151666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h906 : upsilonUpperTerm 100000000 906 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h907 : upsilonUpperTerm 100000000 907 = 100220751 := by
      rw [upsilonUpperTerm_of_factors _ _ [907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h908 : upsilonUpperTerm 100000000 908 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h909 : upsilonUpperTerm 100000000 909 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h910 : upsilonUpperTerm 100000000 910 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h911 : upsilonUpperTerm 100000000 911 = 100219781 := by
      rw [upsilonUpperTerm_of_factors _ _ [911] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h912 : upsilonUpperTerm 100000000 912 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h913 : upsilonUpperTerm 100000000 913 = 122926830 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h914 : upsilonUpperTerm 100000000 914 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h915 : upsilonUpperTerm 100000000 915 = 310000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h916 : upsilonUpperTerm 100000000 916 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h917 : upsilonUpperTerm 100000000 917 = 135384616 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h918 : upsilonUpperTerm 100000000 918 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h919 : upsilonUpperTerm 100000000 919 = 100217865 := by
      rw [upsilonUpperTerm_of_factors _ _ [919] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h920 : upsilonUpperTerm 100000000 920 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h921 : upsilonUpperTerm 100000000 921 = 201307190 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h922 : upsilonUpperTerm 100000000 922 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h923 : upsilonUpperTerm 100000000 923 = 120000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h924 : upsilonUpperTerm 100000000 924 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h925 : upsilonUpperTerm 100000000 925 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h926 : upsilonUpperTerm 100000000 926 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h927 : upsilonUpperTerm 100000000 927 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h928 : upsilonUpperTerm 100000000 928 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 896 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 896 1 = 254545455 := upsilonUpperBlock_step b0 h897
    have b2 : upsilonUpperBlock 100000000 896 2 = 254545455 := upsilonUpperBlock_step b1 h898
    have b3 : upsilonUpperBlock 100000000 896 3 = 368831170 := upsilonUpperBlock_step b2 h899
    have b4 : upsilonUpperBlock 100000000 896 4 = 368831170 := upsilonUpperBlock_step b3 h900
    have b5 : upsilonUpperBlock 100000000 896 5 = 485658094 := upsilonUpperBlock_step b4 h901
    have b6 : upsilonUpperBlock 100000000 896 6 = 485658094 := upsilonUpperBlock_step b5 h902
    have b7 : upsilonUpperBlock 100000000 896 7 = 765023174 := upsilonUpperBlock_step b6 h903
    have b8 : upsilonUpperBlock 100000000 896 8 = 765023174 := upsilonUpperBlock_step b7 h904
    have b9 : upsilonUpperBlock 100000000 896 9 = 916689841 := upsilonUpperBlock_step b8 h905
    have b10 : upsilonUpperBlock 100000000 896 10 = 916689841 := upsilonUpperBlock_step b9 h906
    have b11 : upsilonUpperBlock 100000000 896 11 = 1016910592 := upsilonUpperBlock_step b10 h907
    have b12 : upsilonUpperBlock 100000000 896 12 = 1016910592 := upsilonUpperBlock_step b11 h908
    have b13 : upsilonUpperBlock 100000000 896 13 = 1016910592 := upsilonUpperBlock_step b12 h909
    have b14 : upsilonUpperBlock 100000000 896 14 = 1016910592 := upsilonUpperBlock_step b13 h910
    have b15 : upsilonUpperBlock 100000000 896 15 = 1117130373 := upsilonUpperBlock_step b14 h911
    have b16 : upsilonUpperBlock 100000000 896 16 = 1117130373 := upsilonUpperBlock_step b15 h912
    have b17 : upsilonUpperBlock 100000000 896 17 = 1240057203 := upsilonUpperBlock_step b16 h913
    have b18 : upsilonUpperBlock 100000000 896 18 = 1240057203 := upsilonUpperBlock_step b17 h914
    have b19 : upsilonUpperBlock 100000000 896 19 = 1550057204 := upsilonUpperBlock_step b18 h915
    have b20 : upsilonUpperBlock 100000000 896 20 = 1550057204 := upsilonUpperBlock_step b19 h916
    have b21 : upsilonUpperBlock 100000000 896 21 = 1685441820 := upsilonUpperBlock_step b20 h917
    have b22 : upsilonUpperBlock 100000000 896 22 = 1685441820 := upsilonUpperBlock_step b21 h918
    have b23 : upsilonUpperBlock 100000000 896 23 = 1785659685 := upsilonUpperBlock_step b22 h919
    have b24 : upsilonUpperBlock 100000000 896 24 = 1785659685 := upsilonUpperBlock_step b23 h920
    have b25 : upsilonUpperBlock 100000000 896 25 = 1986966875 := upsilonUpperBlock_step b24 h921
    have b26 : upsilonUpperBlock 100000000 896 26 = 1986966875 := upsilonUpperBlock_step b25 h922
    have b27 : upsilonUpperBlock 100000000 896 27 = 2106966876 := upsilonUpperBlock_step b26 h923
    have b28 : upsilonUpperBlock 100000000 896 28 = 2106966876 := upsilonUpperBlock_step b27 h924
    have b29 : upsilonUpperBlock 100000000 896 29 = 2106966876 := upsilonUpperBlock_step b28 h925
    have b30 : upsilonUpperBlock 100000000 896 30 = 2106966876 := upsilonUpperBlock_step b29 h926
    have b31 : upsilonUpperBlock 100000000 896 31 = 2106966876 := upsilonUpperBlock_step b30 h927
    have b32 : upsilonUpperBlock 100000000 896 32 = 2106966876 := upsilonUpperBlock_step b31 h928
    exact b32
  ·
    have h929 : upsilonUpperTerm 100000000 929 = 100215518 := by
      rw [upsilonUpperTerm_of_factors _ _ [929] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h930 : upsilonUpperTerm 100000000 930 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h931 : upsilonUpperTerm 100000000 931 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h932 : upsilonUpperTerm 100000000 932 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h933 : upsilonUpperTerm 100000000 933 = 201290323 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h934 : upsilonUpperTerm 100000000 934 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h935 : upsilonUpperTerm 100000000 935 = 202500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h936 : upsilonUpperTerm 100000000 936 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h937 : upsilonUpperTerm 100000000 937 = 100213676 := by
      rw [upsilonUpperTerm_of_factors _ _ [937] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h938 : upsilonUpperTerm 100000000 938 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h939 : upsilonUpperTerm 100000000 939 = 201282052 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h940 : upsilonUpperTerm 100000000 940 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h941 : upsilonUpperTerm 100000000 941 = 100212766 := by
      rw [upsilonUpperTerm_of_factors _ _ [941] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h942 : upsilonUpperTerm 100000000 942 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h943 : upsilonUpperTerm 100000000 943 = 114545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h944 : upsilonUpperTerm 100000000 944 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h945 : upsilonUpperTerm 100000000 945 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h946 : upsilonUpperTerm 100000000 946 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h947 : upsilonUpperTerm 100000000 947 = 100211417 := by
      rw [upsilonUpperTerm_of_factors _ _ [947] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h948 : upsilonUpperTerm 100000000 948 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h949 : upsilonUpperTerm 100000000 949 = 119907408 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h950 : upsilonUpperTerm 100000000 950 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h951 : upsilonUpperTerm 100000000 951 = 201265823 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h952 : upsilonUpperTerm 100000000 952 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h953 : upsilonUpperTerm 100000000 953 = 100210085 := by
      rw [upsilonUpperTerm_of_factors _ _ [953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h954 : upsilonUpperTerm 100000000 954 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h955 : upsilonUpperTerm 100000000 955 = 151578948 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h956 : upsilonUpperTerm 100000000 956 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h957 : upsilonUpperTerm 100000000 957 = 257142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h958 : upsilonUpperTerm 100000000 958 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h959 : upsilonUpperTerm 100000000 959 = 135294118 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h960 : upsilonUpperTerm 100000000 960 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 928 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 928 1 = 100215518 := upsilonUpperBlock_step b0 h929
    have b2 : upsilonUpperBlock 100000000 928 2 = 100215518 := upsilonUpperBlock_step b1 h930
    have b3 : upsilonUpperBlock 100000000 928 3 = 100215518 := upsilonUpperBlock_step b2 h931
    have b4 : upsilonUpperBlock 100000000 928 4 = 100215518 := upsilonUpperBlock_step b3 h932
    have b5 : upsilonUpperBlock 100000000 928 5 = 301505841 := upsilonUpperBlock_step b4 h933
    have b6 : upsilonUpperBlock 100000000 928 6 = 301505841 := upsilonUpperBlock_step b5 h934
    have b7 : upsilonUpperBlock 100000000 928 7 = 504005842 := upsilonUpperBlock_step b6 h935
    have b8 : upsilonUpperBlock 100000000 928 8 = 504005842 := upsilonUpperBlock_step b7 h936
    have b9 : upsilonUpperBlock 100000000 928 9 = 604219518 := upsilonUpperBlock_step b8 h937
    have b10 : upsilonUpperBlock 100000000 928 10 = 604219518 := upsilonUpperBlock_step b9 h938
    have b11 : upsilonUpperBlock 100000000 928 11 = 805501570 := upsilonUpperBlock_step b10 h939
    have b12 : upsilonUpperBlock 100000000 928 12 = 805501570 := upsilonUpperBlock_step b11 h940
    have b13 : upsilonUpperBlock 100000000 928 13 = 905714336 := upsilonUpperBlock_step b12 h941
    have b14 : upsilonUpperBlock 100000000 928 14 = 905714336 := upsilonUpperBlock_step b13 h942
    have b15 : upsilonUpperBlock 100000000 928 15 = 1020259791 := upsilonUpperBlock_step b14 h943
    have b16 : upsilonUpperBlock 100000000 928 16 = 1020259791 := upsilonUpperBlock_step b15 h944
    have b17 : upsilonUpperBlock 100000000 928 17 = 1020259791 := upsilonUpperBlock_step b16 h945
    have b18 : upsilonUpperBlock 100000000 928 18 = 1020259791 := upsilonUpperBlock_step b17 h946
    have b19 : upsilonUpperBlock 100000000 928 19 = 1120471208 := upsilonUpperBlock_step b18 h947
    have b20 : upsilonUpperBlock 100000000 928 20 = 1120471208 := upsilonUpperBlock_step b19 h948
    have b21 : upsilonUpperBlock 100000000 928 21 = 1240378616 := upsilonUpperBlock_step b20 h949
    have b22 : upsilonUpperBlock 100000000 928 22 = 1240378616 := upsilonUpperBlock_step b21 h950
    have b23 : upsilonUpperBlock 100000000 928 23 = 1441644439 := upsilonUpperBlock_step b22 h951
    have b24 : upsilonUpperBlock 100000000 928 24 = 1441644439 := upsilonUpperBlock_step b23 h952
    have b25 : upsilonUpperBlock 100000000 928 25 = 1541854524 := upsilonUpperBlock_step b24 h953
    have b26 : upsilonUpperBlock 100000000 928 26 = 1541854524 := upsilonUpperBlock_step b25 h954
    have b27 : upsilonUpperBlock 100000000 928 27 = 1693433472 := upsilonUpperBlock_step b26 h955
    have b28 : upsilonUpperBlock 100000000 928 28 = 1693433472 := upsilonUpperBlock_step b27 h956
    have b29 : upsilonUpperBlock 100000000 928 29 = 1950576330 := upsilonUpperBlock_step b28 h957
    have b30 : upsilonUpperBlock 100000000 928 30 = 1950576330 := upsilonUpperBlock_step b29 h958
    have b31 : upsilonUpperBlock 100000000 928 31 = 2085870448 := upsilonUpperBlock_step b30 h959
    have b32 : upsilonUpperBlock 100000000 928 32 = 2085870448 := upsilonUpperBlock_step b31 h960
    exact b32
  ·
    have h961 : upsilonUpperTerm 100000000 961 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h962 : upsilonUpperTerm 100000000 962 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h963 : upsilonUpperTerm 100000000 963 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h964 : upsilonUpperTerm 100000000 964 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h965 : upsilonUpperTerm 100000000 965 = 151562501 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h966 : upsilonUpperTerm 100000000 966 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h967 : upsilonUpperTerm 100000000 967 = 100207040 := by
      rw [upsilonUpperTerm_of_factors _ _ [967] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h968 : upsilonUpperTerm 100000000 968 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h969 : upsilonUpperTerm 100000000 969 = 250000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h970 : upsilonUpperTerm 100000000 970 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h971 : upsilonUpperTerm 100000000 971 = 100206186 := by
      rw [upsilonUpperTerm_of_factors _ _ [971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h972 : upsilonUpperTerm 100000000 972 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h973 : upsilonUpperTerm 100000000 973 = 135265701 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h974 : upsilonUpperTerm 100000000 974 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h975 : upsilonUpperTerm 100000000 975 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h976 : upsilonUpperTerm 100000000 976 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h977 : upsilonUpperTerm 100000000 977 = 100204919 := by
      rw [upsilonUpperTerm_of_factors _ _ [977] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h978 : upsilonUpperTerm 100000000 978 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h979 : upsilonUpperTerm 100000000 979 = 122727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h980 : upsilonUpperTerm 100000000 980 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h981 : upsilonUpperTerm 100000000 981 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h982 : upsilonUpperTerm 100000000 982 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h983 : upsilonUpperTerm 100000000 983 = 100203666 := by
      rw [upsilonUpperTerm_of_factors _ _ [983] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h984 : upsilonUpperTerm 100000000 984 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h985 : upsilonUpperTerm 100000000 985 = 151530613 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h986 : upsilonUpperTerm 100000000 986 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h987 : upsilonUpperTerm 100000000 987 = 278260870 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h988 : upsilonUpperTerm 100000000 988 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h989 : upsilonUpperTerm 100000000 989 = 114285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h990 : upsilonUpperTerm 100000000 990 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h991 : upsilonUpperTerm 100000000 991 = 100202021 := by
      rw [upsilonUpperTerm_of_factors _ _ [991] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h992 : upsilonUpperTerm 100000000 992 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 960 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 960 1 = 0 := upsilonUpperBlock_step b0 h961
    have b2 : upsilonUpperBlock 100000000 960 2 = 0 := upsilonUpperBlock_step b1 h962
    have b3 : upsilonUpperBlock 100000000 960 3 = 0 := upsilonUpperBlock_step b2 h963
    have b4 : upsilonUpperBlock 100000000 960 4 = 0 := upsilonUpperBlock_step b3 h964
    have b5 : upsilonUpperBlock 100000000 960 5 = 151562501 := upsilonUpperBlock_step b4 h965
    have b6 : upsilonUpperBlock 100000000 960 6 = 151562501 := upsilonUpperBlock_step b5 h966
    have b7 : upsilonUpperBlock 100000000 960 7 = 251769541 := upsilonUpperBlock_step b6 h967
    have b8 : upsilonUpperBlock 100000000 960 8 = 251769541 := upsilonUpperBlock_step b7 h968
    have b9 : upsilonUpperBlock 100000000 960 9 = 501769542 := upsilonUpperBlock_step b8 h969
    have b10 : upsilonUpperBlock 100000000 960 10 = 501769542 := upsilonUpperBlock_step b9 h970
    have b11 : upsilonUpperBlock 100000000 960 11 = 601975728 := upsilonUpperBlock_step b10 h971
    have b12 : upsilonUpperBlock 100000000 960 12 = 601975728 := upsilonUpperBlock_step b11 h972
    have b13 : upsilonUpperBlock 100000000 960 13 = 737241429 := upsilonUpperBlock_step b12 h973
    have b14 : upsilonUpperBlock 100000000 960 14 = 737241429 := upsilonUpperBlock_step b13 h974
    have b15 : upsilonUpperBlock 100000000 960 15 = 737241429 := upsilonUpperBlock_step b14 h975
    have b16 : upsilonUpperBlock 100000000 960 16 = 737241429 := upsilonUpperBlock_step b15 h976
    have b17 : upsilonUpperBlock 100000000 960 17 = 837446348 := upsilonUpperBlock_step b16 h977
    have b18 : upsilonUpperBlock 100000000 960 18 = 837446348 := upsilonUpperBlock_step b17 h978
    have b19 : upsilonUpperBlock 100000000 960 19 = 960173621 := upsilonUpperBlock_step b18 h979
    have b20 : upsilonUpperBlock 100000000 960 20 = 960173621 := upsilonUpperBlock_step b19 h980
    have b21 : upsilonUpperBlock 100000000 960 21 = 960173621 := upsilonUpperBlock_step b20 h981
    have b22 : upsilonUpperBlock 100000000 960 22 = 960173621 := upsilonUpperBlock_step b21 h982
    have b23 : upsilonUpperBlock 100000000 960 23 = 1060377287 := upsilonUpperBlock_step b22 h983
    have b24 : upsilonUpperBlock 100000000 960 24 = 1060377287 := upsilonUpperBlock_step b23 h984
    have b25 : upsilonUpperBlock 100000000 960 25 = 1211907900 := upsilonUpperBlock_step b24 h985
    have b26 : upsilonUpperBlock 100000000 960 26 = 1211907900 := upsilonUpperBlock_step b25 h986
    have b27 : upsilonUpperBlock 100000000 960 27 = 1490168770 := upsilonUpperBlock_step b26 h987
    have b28 : upsilonUpperBlock 100000000 960 28 = 1490168770 := upsilonUpperBlock_step b27 h988
    have b29 : upsilonUpperBlock 100000000 960 29 = 1604454485 := upsilonUpperBlock_step b28 h989
    have b30 : upsilonUpperBlock 100000000 960 30 = 1604454485 := upsilonUpperBlock_step b29 h990
    have b31 : upsilonUpperBlock 100000000 960 31 = 1704656506 := upsilonUpperBlock_step b30 h991
    have b32 : upsilonUpperBlock 100000000 960 32 = 1704656506 := upsilonUpperBlock_step b31 h992
    exact b32
  ·
    have h993 : upsilonUpperTerm 100000000 993 = 201212122 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h994 : upsilonUpperTerm 100000000 994 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h995 : upsilonUpperTerm 100000000 995 = 151515152 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h996 : upsilonUpperTerm 100000000 996 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h997 : upsilonUpperTerm 100000000 997 = 100200804 := by
      rw [upsilonUpperTerm_of_factors _ _ [997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h998 : upsilonUpperTerm 100000000 998 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h999 : upsilonUpperTerm 100000000 999 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1000 : upsilonUpperTerm 100000000 1000 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1001 : upsilonUpperTerm 100000000 1001 = 186666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1002 : upsilonUpperTerm 100000000 1002 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1003 : upsilonUpperTerm 100000000 1003 = 116379311 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1004 : upsilonUpperTerm 100000000 1004 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 992 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 992 1 = 201212122 := upsilonUpperBlock_step b0 h993
    have b2 : upsilonUpperBlock 100000000 992 2 = 201212122 := upsilonUpperBlock_step b1 h994
    have b3 : upsilonUpperBlock 100000000 992 3 = 352727274 := upsilonUpperBlock_step b2 h995
    have b4 : upsilonUpperBlock 100000000 992 4 = 352727274 := upsilonUpperBlock_step b3 h996
    have b5 : upsilonUpperBlock 100000000 992 5 = 452928078 := upsilonUpperBlock_step b4 h997
    have b6 : upsilonUpperBlock 100000000 992 6 = 452928078 := upsilonUpperBlock_step b5 h998
    have b7 : upsilonUpperBlock 100000000 992 7 = 452928078 := upsilonUpperBlock_step b6 h999
    have b8 : upsilonUpperBlock 100000000 992 8 = 452928078 := upsilonUpperBlock_step b7 h1000
    have b9 : upsilonUpperBlock 100000000 992 9 = 639594745 := upsilonUpperBlock_step b8 h1001
    have b10 : upsilonUpperBlock 100000000 992 10 = 639594745 := upsilonUpperBlock_step b9 h1002
    have b11 : upsilonUpperBlock 100000000 992 11 = 755974056 := upsilonUpperBlock_step b10 h1003
    have b12 : upsilonUpperBlock 100000000 992 12 = 755974056 := upsilonUpperBlock_step b11 h1004
    exact b12
  ·
    have h1005 : upsilonUpperTerm 100000000 1005 = 309090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1006 : upsilonUpperTerm 100000000 1006 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1007 : upsilonUpperTerm 100000000 1007 = 115384616 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1008 : upsilonUpperTerm 100000000 1008 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1009 : upsilonUpperTerm 100000000 1009 = 100198413 := by
      rw [upsilonUpperTerm_of_factors _ _ [1009] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1010 : upsilonUpperTerm 100000000 1010 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1011 : upsilonUpperTerm 100000000 1011 = 201190477 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1012 : upsilonUpperTerm 100000000 1012 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1013 : upsilonUpperTerm 100000000 1013 = 100197629 := by
      rw [upsilonUpperTerm_of_factors _ _ [1013] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1014 : upsilonUpperTerm 100000000 1014 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1015 : upsilonUpperTerm 100000000 1015 = 214285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1016 : upsilonUpperTerm 100000000 1016 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1017 : upsilonUpperTerm 100000000 1017 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1018 : upsilonUpperTerm 100000000 1018 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1019 : upsilonUpperTerm 100000000 1019 = 100196464 := by
      rw [upsilonUpperTerm_of_factors _ _ [1019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1020 : upsilonUpperTerm 100000000 1020 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1021 : upsilonUpperTerm 100000000 1021 = 100196079 := by
      rw [upsilonUpperTerm_of_factors _ _ [1021] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1022 : upsilonUpperTerm 100000000 1022 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1023 : upsilonUpperTerm 100000000 1023 = 256000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1024 : upsilonUpperTerm 100000000 1024 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1004 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1004 1 = 309090910 := upsilonUpperBlock_step b0 h1005
    have b2 : upsilonUpperBlock 100000000 1004 2 = 309090910 := upsilonUpperBlock_step b1 h1006
    have b3 : upsilonUpperBlock 100000000 1004 3 = 424475526 := upsilonUpperBlock_step b2 h1007
    have b4 : upsilonUpperBlock 100000000 1004 4 = 424475526 := upsilonUpperBlock_step b3 h1008
    have b5 : upsilonUpperBlock 100000000 1004 5 = 524673939 := upsilonUpperBlock_step b4 h1009
    have b6 : upsilonUpperBlock 100000000 1004 6 = 524673939 := upsilonUpperBlock_step b5 h1010
    have b7 : upsilonUpperBlock 100000000 1004 7 = 725864416 := upsilonUpperBlock_step b6 h1011
    have b8 : upsilonUpperBlock 100000000 1004 8 = 725864416 := upsilonUpperBlock_step b7 h1012
    have b9 : upsilonUpperBlock 100000000 1004 9 = 826062045 := upsilonUpperBlock_step b8 h1013
    have b10 : upsilonUpperBlock 100000000 1004 10 = 826062045 := upsilonUpperBlock_step b9 h1014
    have b11 : upsilonUpperBlock 100000000 1004 11 = 1040347760 := upsilonUpperBlock_step b10 h1015
    have b12 : upsilonUpperBlock 100000000 1004 12 = 1040347760 := upsilonUpperBlock_step b11 h1016
    have b13 : upsilonUpperBlock 100000000 1004 13 = 1040347760 := upsilonUpperBlock_step b12 h1017
    have b14 : upsilonUpperBlock 100000000 1004 14 = 1040347760 := upsilonUpperBlock_step b13 h1018
    have b15 : upsilonUpperBlock 100000000 1004 15 = 1140544224 := upsilonUpperBlock_step b14 h1019
    have b16 : upsilonUpperBlock 100000000 1004 16 = 1140544224 := upsilonUpperBlock_step b15 h1020
    have b17 : upsilonUpperBlock 100000000 1004 17 = 1240740303 := upsilonUpperBlock_step b16 h1021
    have b18 : upsilonUpperBlock 100000000 1004 18 = 1240740303 := upsilonUpperBlock_step b17 h1022
    have b19 : upsilonUpperBlock 100000000 1004 19 = 1496740304 := upsilonUpperBlock_step b18 h1023
    have b20 : upsilonUpperBlock 100000000 1004 20 = 1496740304 := upsilonUpperBlock_step b19 h1024
    exact b20
  ·
    have h1025 : upsilonUpperTerm 100000000 1025 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1026 : upsilonUpperTerm 100000000 1026 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1027 : upsilonUpperTerm 100000000 1027 = 119658120 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1028 : upsilonUpperTerm 100000000 1028 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1029 : upsilonUpperTerm 100000000 1029 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1030 : upsilonUpperTerm 100000000 1030 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1031 : upsilonUpperTerm 100000000 1031 = 100194175 := by
      rw [upsilonUpperTerm_of_factors _ _ [1031] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1032 : upsilonUpperTerm 100000000 1032 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1033 : upsilonUpperTerm 100000000 1033 = 100193799 := by
      rw [upsilonUpperTerm_of_factors _ _ [1033] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1034 : upsilonUpperTerm 100000000 1034 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1035 : upsilonUpperTerm 100000000 1035 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1036 : upsilonUpperTerm 100000000 1036 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1037 : upsilonUpperTerm 100000000 1037 = 116250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1038 : upsilonUpperTerm 100000000 1038 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1039 : upsilonUpperTerm 100000000 1039 = 100192679 := by
      rw [upsilonUpperTerm_of_factors _ _ [1039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1040 : upsilonUpperTerm 100000000 1040 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1041 : upsilonUpperTerm 100000000 1041 = 201156070 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1042 : upsilonUpperTerm 100000000 1042 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1043 : upsilonUpperTerm 100000000 1043 = 135135136 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1044 : upsilonUpperTerm 100000000 1044 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1045 : upsilonUpperTerm 100000000 1045 = 200000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1046 : upsilonUpperTerm 100000000 1046 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1047 : upsilonUpperTerm 100000000 1047 = 201149426 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1048 : upsilonUpperTerm 100000000 1048 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1049 : upsilonUpperTerm 100000000 1049 = 100190840 := by
      rw [upsilonUpperTerm_of_factors _ _ [1049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1050 : upsilonUpperTerm 100000000 1050 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1051 : upsilonUpperTerm 100000000 1051 = 100190477 := by
      rw [upsilonUpperTerm_of_factors _ _ [1051] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1052 : upsilonUpperTerm 100000000 1052 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1053 : upsilonUpperTerm 100000000 1053 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1054 : upsilonUpperTerm 100000000 1054 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1055 : upsilonUpperTerm 100000000 1055 = 151428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1056 : upsilonUpperTerm 100000000 1056 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1024 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1024 1 = 0 := upsilonUpperBlock_step b0 h1025
    have b2 : upsilonUpperBlock 100000000 1024 2 = 0 := upsilonUpperBlock_step b1 h1026
    have b3 : upsilonUpperBlock 100000000 1024 3 = 119658120 := upsilonUpperBlock_step b2 h1027
    have b4 : upsilonUpperBlock 100000000 1024 4 = 119658120 := upsilonUpperBlock_step b3 h1028
    have b5 : upsilonUpperBlock 100000000 1024 5 = 119658120 := upsilonUpperBlock_step b4 h1029
    have b6 : upsilonUpperBlock 100000000 1024 6 = 119658120 := upsilonUpperBlock_step b5 h1030
    have b7 : upsilonUpperBlock 100000000 1024 7 = 219852295 := upsilonUpperBlock_step b6 h1031
    have b8 : upsilonUpperBlock 100000000 1024 8 = 219852295 := upsilonUpperBlock_step b7 h1032
    have b9 : upsilonUpperBlock 100000000 1024 9 = 320046094 := upsilonUpperBlock_step b8 h1033
    have b10 : upsilonUpperBlock 100000000 1024 10 = 320046094 := upsilonUpperBlock_step b9 h1034
    have b11 : upsilonUpperBlock 100000000 1024 11 = 320046094 := upsilonUpperBlock_step b10 h1035
    have b12 : upsilonUpperBlock 100000000 1024 12 = 320046094 := upsilonUpperBlock_step b11 h1036
    have b13 : upsilonUpperBlock 100000000 1024 13 = 436296095 := upsilonUpperBlock_step b12 h1037
    have b14 : upsilonUpperBlock 100000000 1024 14 = 436296095 := upsilonUpperBlock_step b13 h1038
    have b15 : upsilonUpperBlock 100000000 1024 15 = 536488774 := upsilonUpperBlock_step b14 h1039
    have b16 : upsilonUpperBlock 100000000 1024 16 = 536488774 := upsilonUpperBlock_step b15 h1040
    have b17 : upsilonUpperBlock 100000000 1024 17 = 737644844 := upsilonUpperBlock_step b16 h1041
    have b18 : upsilonUpperBlock 100000000 1024 18 = 737644844 := upsilonUpperBlock_step b17 h1042
    have b19 : upsilonUpperBlock 100000000 1024 19 = 872779980 := upsilonUpperBlock_step b18 h1043
    have b20 : upsilonUpperBlock 100000000 1024 20 = 872779980 := upsilonUpperBlock_step b19 h1044
    have b21 : upsilonUpperBlock 100000000 1024 21 = 1072779981 := upsilonUpperBlock_step b20 h1045
    have b22 : upsilonUpperBlock 100000000 1024 22 = 1072779981 := upsilonUpperBlock_step b21 h1046
    have b23 : upsilonUpperBlock 100000000 1024 23 = 1273929407 := upsilonUpperBlock_step b22 h1047
    have b24 : upsilonUpperBlock 100000000 1024 24 = 1273929407 := upsilonUpperBlock_step b23 h1048
    have b25 : upsilonUpperBlock 100000000 1024 25 = 1374120247 := upsilonUpperBlock_step b24 h1049
    have b26 : upsilonUpperBlock 100000000 1024 26 = 1374120247 := upsilonUpperBlock_step b25 h1050
    have b27 : upsilonUpperBlock 100000000 1024 27 = 1474310724 := upsilonUpperBlock_step b26 h1051
    have b28 : upsilonUpperBlock 100000000 1024 28 = 1474310724 := upsilonUpperBlock_step b27 h1052
    have b29 : upsilonUpperBlock 100000000 1024 29 = 1474310724 := upsilonUpperBlock_step b28 h1053
    have b30 : upsilonUpperBlock 100000000 1024 30 = 1474310724 := upsilonUpperBlock_step b29 h1054
    have b31 : upsilonUpperBlock 100000000 1024 31 = 1625739296 := upsilonUpperBlock_step b30 h1055
    have b32 : upsilonUpperBlock 100000000 1024 32 = 1625739296 := upsilonUpperBlock_step b31 h1056
    exact b32
  ·
    have h1057 : upsilonUpperTerm 100000000 1057 = 135111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1058 : upsilonUpperTerm 100000000 1058 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1059 : upsilonUpperTerm 100000000 1059 = 201136364 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1060 : upsilonUpperTerm 100000000 1060 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1061 : upsilonUpperTerm 100000000 1061 = 100188680 := by
      rw [upsilonUpperTerm_of_factors _ _ [1061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1062 : upsilonUpperTerm 100000000 1062 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1063 : upsilonUpperTerm 100000000 1063 = 100188324 := by
      rw [upsilonUpperTerm_of_factors _ _ [1063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1064 : upsilonUpperTerm 100000000 1064 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1065 : upsilonUpperTerm 100000000 1065 = 308571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1066 : upsilonUpperTerm 100000000 1066 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1067 : upsilonUpperTerm 100000000 1067 = 122500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1068 : upsilonUpperTerm 100000000 1068 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1069 : upsilonUpperTerm 100000000 1069 = 100187266 := by
      rw [upsilonUpperTerm_of_factors _ _ [1069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1070 : upsilonUpperTerm 100000000 1070 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1071 : upsilonUpperTerm 100000000 1071 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1072 : upsilonUpperTerm 100000000 1072 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1073 : upsilonUpperTerm 100000000 1073 = 113095239 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1074 : upsilonUpperTerm 100000000 1074 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1075 : upsilonUpperTerm 100000000 1075 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1076 : upsilonUpperTerm 100000000 1076 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1077 : upsilonUpperTerm 100000000 1077 = 201117319 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1078 : upsilonUpperTerm 100000000 1078 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1079 : upsilonUpperTerm 100000000 1079 = 119512196 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1080 : upsilonUpperTerm 100000000 1080 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1081 : upsilonUpperTerm 100000000 1081 = 113833993 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1082 : upsilonUpperTerm 100000000 1082 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1083 : upsilonUpperTerm 100000000 1083 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1084 : upsilonUpperTerm 100000000 1084 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1085 : upsilonUpperTerm 100000000 1085 = 213333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1086 : upsilonUpperTerm 100000000 1086 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1087 : upsilonUpperTerm 100000000 1087 = 100184163 := by
      rw [upsilonUpperTerm_of_factors _ _ [1087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1088 : upsilonUpperTerm 100000000 1088 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1056 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1056 1 = 135111112 := upsilonUpperBlock_step b0 h1057
    have b2 : upsilonUpperBlock 100000000 1056 2 = 135111112 := upsilonUpperBlock_step b1 h1058
    have b3 : upsilonUpperBlock 100000000 1056 3 = 336247476 := upsilonUpperBlock_step b2 h1059
    have b4 : upsilonUpperBlock 100000000 1056 4 = 336247476 := upsilonUpperBlock_step b3 h1060
    have b5 : upsilonUpperBlock 100000000 1056 5 = 436436156 := upsilonUpperBlock_step b4 h1061
    have b6 : upsilonUpperBlock 100000000 1056 6 = 436436156 := upsilonUpperBlock_step b5 h1062
    have b7 : upsilonUpperBlock 100000000 1056 7 = 536624480 := upsilonUpperBlock_step b6 h1063
    have b8 : upsilonUpperBlock 100000000 1056 8 = 536624480 := upsilonUpperBlock_step b7 h1064
    have b9 : upsilonUpperBlock 100000000 1056 9 = 845195909 := upsilonUpperBlock_step b8 h1065
    have b10 : upsilonUpperBlock 100000000 1056 10 = 845195909 := upsilonUpperBlock_step b9 h1066
    have b11 : upsilonUpperBlock 100000000 1056 11 = 967695910 := upsilonUpperBlock_step b10 h1067
    have b12 : upsilonUpperBlock 100000000 1056 12 = 967695910 := upsilonUpperBlock_step b11 h1068
    have b13 : upsilonUpperBlock 100000000 1056 13 = 1067883176 := upsilonUpperBlock_step b12 h1069
    have b14 : upsilonUpperBlock 100000000 1056 14 = 1067883176 := upsilonUpperBlock_step b13 h1070
    have b15 : upsilonUpperBlock 100000000 1056 15 = 1067883176 := upsilonUpperBlock_step b14 h1071
    have b16 : upsilonUpperBlock 100000000 1056 16 = 1067883176 := upsilonUpperBlock_step b15 h1072
    have b17 : upsilonUpperBlock 100000000 1056 17 = 1180978415 := upsilonUpperBlock_step b16 h1073
    have b18 : upsilonUpperBlock 100000000 1056 18 = 1180978415 := upsilonUpperBlock_step b17 h1074
    have b19 : upsilonUpperBlock 100000000 1056 19 = 1180978415 := upsilonUpperBlock_step b18 h1075
    have b20 : upsilonUpperBlock 100000000 1056 20 = 1180978415 := upsilonUpperBlock_step b19 h1076
    have b21 : upsilonUpperBlock 100000000 1056 21 = 1382095734 := upsilonUpperBlock_step b20 h1077
    have b22 : upsilonUpperBlock 100000000 1056 22 = 1382095734 := upsilonUpperBlock_step b21 h1078
    have b23 : upsilonUpperBlock 100000000 1056 23 = 1501607930 := upsilonUpperBlock_step b22 h1079
    have b24 : upsilonUpperBlock 100000000 1056 24 = 1501607930 := upsilonUpperBlock_step b23 h1080
    have b25 : upsilonUpperBlock 100000000 1056 25 = 1615441923 := upsilonUpperBlock_step b24 h1081
    have b26 : upsilonUpperBlock 100000000 1056 26 = 1615441923 := upsilonUpperBlock_step b25 h1082
    have b27 : upsilonUpperBlock 100000000 1056 27 = 1615441923 := upsilonUpperBlock_step b26 h1083
    have b28 : upsilonUpperBlock 100000000 1056 28 = 1615441923 := upsilonUpperBlock_step b27 h1084
    have b29 : upsilonUpperBlock 100000000 1056 29 = 1828775257 := upsilonUpperBlock_step b28 h1085
    have b30 : upsilonUpperBlock 100000000 1056 30 = 1828775257 := upsilonUpperBlock_step b29 h1086
    have b31 : upsilonUpperBlock 100000000 1056 31 = 1928959420 := upsilonUpperBlock_step b30 h1087
    have b32 : upsilonUpperBlock 100000000 1056 32 = 1928959420 := upsilonUpperBlock_step b31 h1088
    exact b32
  ·
    have h1089 : upsilonUpperTerm 100000000 1089 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1090 : upsilonUpperTerm 100000000 1090 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1091 : upsilonUpperTerm 100000000 1091 = 100183487 := by
      rw [upsilonUpperTerm_of_factors _ _ [1091] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1092 : upsilonUpperTerm 100000000 1092 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1093 : upsilonUpperTerm 100000000 1093 = 100183151 := by
      rw [upsilonUpperTerm_of_factors _ _ [1093] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1094 : upsilonUpperTerm 100000000 1094 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1095 : upsilonUpperTerm 100000000 1095 = 308333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1096 : upsilonUpperTerm 100000000 1096 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1097 : upsilonUpperTerm 100000000 1097 = 100182482 := by
      rw [upsilonUpperTerm_of_factors _ _ [1097] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1098 : upsilonUpperTerm 100000000 1098 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1099 : upsilonUpperTerm 100000000 1099 = 135042736 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1100 : upsilonUpperTerm 100000000 1100 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1101 : upsilonUpperTerm 100000000 1101 = 201092897 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1102 : upsilonUpperTerm 100000000 1102 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1103 : upsilonUpperTerm 100000000 1103 = 100181489 := by
      rw [upsilonUpperTerm_of_factors _ _ [1103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1104 : upsilonUpperTerm 100000000 1104 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1105 : upsilonUpperTerm 100000000 1105 = 196875001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1106 : upsilonUpperTerm 100000000 1106 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1107 : upsilonUpperTerm 100000000 1107 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1108 : upsilonUpperTerm 100000000 1108 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1109 : upsilonUpperTerm 100000000 1109 = 100180506 := by
      rw [upsilonUpperTerm_of_factors _ _ [1109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1110 : upsilonUpperTerm 100000000 1110 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1111 : upsilonUpperTerm 100000000 1111 = 122400001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1112 : upsilonUpperTerm 100000000 1112 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1113 : upsilonUpperTerm 100000000 1113 = 276923077 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1114 : upsilonUpperTerm 100000000 1114 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1115 : upsilonUpperTerm 100000000 1115 = 151351352 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1116 : upsilonUpperTerm 100000000 1116 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1117 : upsilonUpperTerm 100000000 1117 = 100179212 := by
      rw [upsilonUpperTerm_of_factors _ _ [1117] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1118 : upsilonUpperTerm 100000000 1118 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1119 : upsilonUpperTerm 100000000 1119 = 201075269 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1120 : upsilonUpperTerm 100000000 1120 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1088 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1088 1 = 0 := upsilonUpperBlock_step b0 h1089
    have b2 : upsilonUpperBlock 100000000 1088 2 = 0 := upsilonUpperBlock_step b1 h1090
    have b3 : upsilonUpperBlock 100000000 1088 3 = 100183487 := upsilonUpperBlock_step b2 h1091
    have b4 : upsilonUpperBlock 100000000 1088 4 = 100183487 := upsilonUpperBlock_step b3 h1092
    have b5 : upsilonUpperBlock 100000000 1088 5 = 200366638 := upsilonUpperBlock_step b4 h1093
    have b6 : upsilonUpperBlock 100000000 1088 6 = 200366638 := upsilonUpperBlock_step b5 h1094
    have b7 : upsilonUpperBlock 100000000 1088 7 = 508699972 := upsilonUpperBlock_step b6 h1095
    have b8 : upsilonUpperBlock 100000000 1088 8 = 508699972 := upsilonUpperBlock_step b7 h1096
    have b9 : upsilonUpperBlock 100000000 1088 9 = 608882454 := upsilonUpperBlock_step b8 h1097
    have b10 : upsilonUpperBlock 100000000 1088 10 = 608882454 := upsilonUpperBlock_step b9 h1098
    have b11 : upsilonUpperBlock 100000000 1088 11 = 743925190 := upsilonUpperBlock_step b10 h1099
    have b12 : upsilonUpperBlock 100000000 1088 12 = 743925190 := upsilonUpperBlock_step b11 h1100
    have b13 : upsilonUpperBlock 100000000 1088 13 = 945018087 := upsilonUpperBlock_step b12 h1101
    have b14 : upsilonUpperBlock 100000000 1088 14 = 945018087 := upsilonUpperBlock_step b13 h1102
    have b15 : upsilonUpperBlock 100000000 1088 15 = 1045199576 := upsilonUpperBlock_step b14 h1103
    have b16 : upsilonUpperBlock 100000000 1088 16 = 1045199576 := upsilonUpperBlock_step b15 h1104
    have b17 : upsilonUpperBlock 100000000 1088 17 = 1242074577 := upsilonUpperBlock_step b16 h1105
    have b18 : upsilonUpperBlock 100000000 1088 18 = 1242074577 := upsilonUpperBlock_step b17 h1106
    have b19 : upsilonUpperBlock 100000000 1088 19 = 1242074577 := upsilonUpperBlock_step b18 h1107
    have b20 : upsilonUpperBlock 100000000 1088 20 = 1242074577 := upsilonUpperBlock_step b19 h1108
    have b21 : upsilonUpperBlock 100000000 1088 21 = 1342255083 := upsilonUpperBlock_step b20 h1109
    have b22 : upsilonUpperBlock 100000000 1088 22 = 1342255083 := upsilonUpperBlock_step b21 h1110
    have b23 : upsilonUpperBlock 100000000 1088 23 = 1464655084 := upsilonUpperBlock_step b22 h1111
    have b24 : upsilonUpperBlock 100000000 1088 24 = 1464655084 := upsilonUpperBlock_step b23 h1112
    have b25 : upsilonUpperBlock 100000000 1088 25 = 1741578161 := upsilonUpperBlock_step b24 h1113
    have b26 : upsilonUpperBlock 100000000 1088 26 = 1741578161 := upsilonUpperBlock_step b25 h1114
    have b27 : upsilonUpperBlock 100000000 1088 27 = 1892929513 := upsilonUpperBlock_step b26 h1115
    have b28 : upsilonUpperBlock 100000000 1088 28 = 1892929513 := upsilonUpperBlock_step b27 h1116
    have b29 : upsilonUpperBlock 100000000 1088 29 = 1993108725 := upsilonUpperBlock_step b28 h1117
    have b30 : upsilonUpperBlock 100000000 1088 30 = 1993108725 := upsilonUpperBlock_step b29 h1118
    have b31 : upsilonUpperBlock 100000000 1088 31 = 2194183994 := upsilonUpperBlock_step b30 h1119
    have b32 : upsilonUpperBlock 100000000 1088 32 = 2194183994 := upsilonUpperBlock_step b31 h1120
    exact b32

end Subcubic.UpsilonFinite
