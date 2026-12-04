import Subcubic.SelbergPrefixPart06

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_08 :
    selbergScaledBlock 100000000 928 32 = 1829824 ∧
    selbergScaledBlock 100000000 960 32 = 1467074 ∧
    selbergScaledBlock 100000000 992 32 = 1779628 ∧
    selbergScaledBlock 100000000 1024 7 = 203924 ∧
    selbergScaledBlock 100000000 1031 25 = 1146794 ∧
    selbergScaledBlock 100000000 1056 32 = 1488304 ∧
    selbergScaledBlock 100000000 1088 32 = 1599703 ∧
    selbergScaledBlock 100000000 1120 32 = 1380968 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h929 : selbergScaledTerm 100000000 929 = 107758 := by
      rw [selbergScaledTerm_of_factors _ _ [929] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h930 : selbergScaledTerm 100000000 930 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h931 : selbergScaledTerm 100000000 931 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h932 : selbergScaledTerm 100000000 932 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h933 : selbergScaledTerm 100000000 933 = 161290 := by
      rw [selbergScaledTerm_of_factors _ _ [3,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h934 : selbergScaledTerm 100000000 934 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h935 : selbergScaledTerm 100000000 935 = 156250 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h936 : selbergScaledTerm 100000000 936 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h937 : selbergScaledTerm 100000000 937 = 106837 := by
      rw [selbergScaledTerm_of_factors _ _ [937] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h938 : selbergScaledTerm 100000000 938 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h939 : selbergScaledTerm 100000000 939 = 160256 := by
      rw [selbergScaledTerm_of_factors _ _ [3,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h940 : selbergScaledTerm 100000000 940 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h941 : selbergScaledTerm 100000000 941 = 106382 := by
      rw [selbergScaledTerm_of_factors _ _ [941] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h942 : selbergScaledTerm 100000000 942 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h943 : selbergScaledTerm 100000000 943 = 113636 := by
      rw [selbergScaledTerm_of_factors _ _ [23,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h944 : selbergScaledTerm 100000000 944 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h945 : selbergScaledTerm 100000000 945 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h946 : selbergScaledTerm 100000000 946 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h947 : selbergScaledTerm 100000000 947 = 105708 := by
      rw [selbergScaledTerm_of_factors _ _ [947] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h948 : selbergScaledTerm 100000000 948 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h949 : selbergScaledTerm 100000000 949 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [13,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h950 : selbergScaledTerm 100000000 950 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h951 : selbergScaledTerm 100000000 951 = 158227 := by
      rw [selbergScaledTerm_of_factors _ _ [3,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h952 : selbergScaledTerm 100000000 952 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h953 : selbergScaledTerm 100000000 953 = 105042 := by
      rw [selbergScaledTerm_of_factors _ _ [953] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h954 : selbergScaledTerm 100000000 954 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h955 : selbergScaledTerm 100000000 955 = 131578 := by
      rw [selbergScaledTerm_of_factors _ _ [5,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h956 : selbergScaledTerm 100000000 956 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h957 : selbergScaledTerm 100000000 957 = 178571 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h958 : selbergScaledTerm 100000000 958 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h959 : selbergScaledTerm 100000000 959 = 122549 := by
      rw [selbergScaledTerm_of_factors _ _ [7,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h960 : selbergScaledTerm 100000000 960 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 928 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 928 1 = 107758 := selbergScaledBlock_step b0 h929
    have b2 : selbergScaledBlock 100000000 928 2 = 107758 := selbergScaledBlock_step b1 h930
    have b3 : selbergScaledBlock 100000000 928 3 = 107758 := selbergScaledBlock_step b2 h931
    have b4 : selbergScaledBlock 100000000 928 4 = 107758 := selbergScaledBlock_step b3 h932
    have b5 : selbergScaledBlock 100000000 928 5 = 269048 := selbergScaledBlock_step b4 h933
    have b6 : selbergScaledBlock 100000000 928 6 = 269048 := selbergScaledBlock_step b5 h934
    have b7 : selbergScaledBlock 100000000 928 7 = 425298 := selbergScaledBlock_step b6 h935
    have b8 : selbergScaledBlock 100000000 928 8 = 425298 := selbergScaledBlock_step b7 h936
    have b9 : selbergScaledBlock 100000000 928 9 = 532135 := selbergScaledBlock_step b8 h937
    have b10 : selbergScaledBlock 100000000 928 10 = 532135 := selbergScaledBlock_step b9 h938
    have b11 : selbergScaledBlock 100000000 928 11 = 692391 := selbergScaledBlock_step b10 h939
    have b12 : selbergScaledBlock 100000000 928 12 = 692391 := selbergScaledBlock_step b11 h940
    have b13 : selbergScaledBlock 100000000 928 13 = 798773 := selbergScaledBlock_step b12 h941
    have b14 : selbergScaledBlock 100000000 928 14 = 798773 := selbergScaledBlock_step b13 h942
    have b15 : selbergScaledBlock 100000000 928 15 = 912409 := selbergScaledBlock_step b14 h943
    have b16 : selbergScaledBlock 100000000 928 16 = 912409 := selbergScaledBlock_step b15 h944
    have b17 : selbergScaledBlock 100000000 928 17 = 912409 := selbergScaledBlock_step b16 h945
    have b18 : selbergScaledBlock 100000000 928 18 = 912409 := selbergScaledBlock_step b17 h946
    have b19 : selbergScaledBlock 100000000 928 19 = 1018117 := selbergScaledBlock_step b18 h947
    have b20 : selbergScaledBlock 100000000 928 20 = 1018117 := selbergScaledBlock_step b19 h948
    have b21 : selbergScaledBlock 100000000 928 21 = 1133857 := selbergScaledBlock_step b20 h949
    have b22 : selbergScaledBlock 100000000 928 22 = 1133857 := selbergScaledBlock_step b21 h950
    have b23 : selbergScaledBlock 100000000 928 23 = 1292084 := selbergScaledBlock_step b22 h951
    have b24 : selbergScaledBlock 100000000 928 24 = 1292084 := selbergScaledBlock_step b23 h952
    have b25 : selbergScaledBlock 100000000 928 25 = 1397126 := selbergScaledBlock_step b24 h953
    have b26 : selbergScaledBlock 100000000 928 26 = 1397126 := selbergScaledBlock_step b25 h954
    have b27 : selbergScaledBlock 100000000 928 27 = 1528704 := selbergScaledBlock_step b26 h955
    have b28 : selbergScaledBlock 100000000 928 28 = 1528704 := selbergScaledBlock_step b27 h956
    have b29 : selbergScaledBlock 100000000 928 29 = 1707275 := selbergScaledBlock_step b28 h957
    have b30 : selbergScaledBlock 100000000 928 30 = 1707275 := selbergScaledBlock_step b29 h958
    have b31 : selbergScaledBlock 100000000 928 31 = 1829824 := selbergScaledBlock_step b30 h959
    have b32 : selbergScaledBlock 100000000 928 32 = 1829824 := selbergScaledBlock_step b31 h960
    exact b32
  ·
    have h961 : selbergScaledTerm 100000000 961 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [31,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h962 : selbergScaledTerm 100000000 962 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h963 : selbergScaledTerm 100000000 963 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h964 : selbergScaledTerm 100000000 964 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h965 : selbergScaledTerm 100000000 965 = 130208 := by
      rw [selbergScaledTerm_of_factors _ _ [5,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h966 : selbergScaledTerm 100000000 966 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h967 : selbergScaledTerm 100000000 967 = 103519 := by
      rw [selbergScaledTerm_of_factors _ _ [967] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h968 : selbergScaledTerm 100000000 968 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h969 : selbergScaledTerm 100000000 969 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h970 : selbergScaledTerm 100000000 970 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h971 : selbergScaledTerm 100000000 971 = 103092 := by
      rw [selbergScaledTerm_of_factors _ _ [971] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h972 : selbergScaledTerm 100000000 972 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h973 : selbergScaledTerm 100000000 973 = 120772 := by
      rw [selbergScaledTerm_of_factors _ _ [7,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h974 : selbergScaledTerm 100000000 974 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h975 : selbergScaledTerm 100000000 975 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h976 : selbergScaledTerm 100000000 976 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h977 : selbergScaledTerm 100000000 977 = 102459 := by
      rw [selbergScaledTerm_of_factors _ _ [977] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h978 : selbergScaledTerm 100000000 978 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h979 : selbergScaledTerm 100000000 979 = 113636 := by
      rw [selbergScaledTerm_of_factors _ _ [11,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h980 : selbergScaledTerm 100000000 980 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h981 : selbergScaledTerm 100000000 981 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h982 : selbergScaledTerm 100000000 982 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h983 : selbergScaledTerm 100000000 983 = 101832 := by
      rw [selbergScaledTerm_of_factors _ _ [983] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h984 : selbergScaledTerm 100000000 984 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h985 : selbergScaledTerm 100000000 985 = 127551 := by
      rw [selbergScaledTerm_of_factors _ _ [5,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h986 : selbergScaledTerm 100000000 986 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h987 : selbergScaledTerm 100000000 987 = 181159 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h988 : selbergScaledTerm 100000000 988 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h989 : selbergScaledTerm 100000000 989 = 108225 := by
      rw [selbergScaledTerm_of_factors _ _ [23,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h990 : selbergScaledTerm 100000000 990 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h991 : selbergScaledTerm 100000000 991 = 101010 := by
      rw [selbergScaledTerm_of_factors _ _ [991] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h992 : selbergScaledTerm 100000000 992 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 960 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 960 1 = 0 := selbergScaledBlock_step b0 h961
    have b2 : selbergScaledBlock 100000000 960 2 = 0 := selbergScaledBlock_step b1 h962
    have b3 : selbergScaledBlock 100000000 960 3 = 0 := selbergScaledBlock_step b2 h963
    have b4 : selbergScaledBlock 100000000 960 4 = 0 := selbergScaledBlock_step b3 h964
    have b5 : selbergScaledBlock 100000000 960 5 = 130208 := selbergScaledBlock_step b4 h965
    have b6 : selbergScaledBlock 100000000 960 6 = 130208 := selbergScaledBlock_step b5 h966
    have b7 : selbergScaledBlock 100000000 960 7 = 233727 := selbergScaledBlock_step b6 h967
    have b8 : selbergScaledBlock 100000000 960 8 = 233727 := selbergScaledBlock_step b7 h968
    have b9 : selbergScaledBlock 100000000 960 9 = 407338 := selbergScaledBlock_step b8 h969
    have b10 : selbergScaledBlock 100000000 960 10 = 407338 := selbergScaledBlock_step b9 h970
    have b11 : selbergScaledBlock 100000000 960 11 = 510430 := selbergScaledBlock_step b10 h971
    have b12 : selbergScaledBlock 100000000 960 12 = 510430 := selbergScaledBlock_step b11 h972
    have b13 : selbergScaledBlock 100000000 960 13 = 631202 := selbergScaledBlock_step b12 h973
    have b14 : selbergScaledBlock 100000000 960 14 = 631202 := selbergScaledBlock_step b13 h974
    have b15 : selbergScaledBlock 100000000 960 15 = 631202 := selbergScaledBlock_step b14 h975
    have b16 : selbergScaledBlock 100000000 960 16 = 631202 := selbergScaledBlock_step b15 h976
    have b17 : selbergScaledBlock 100000000 960 17 = 733661 := selbergScaledBlock_step b16 h977
    have b18 : selbergScaledBlock 100000000 960 18 = 733661 := selbergScaledBlock_step b17 h978
    have b19 : selbergScaledBlock 100000000 960 19 = 847297 := selbergScaledBlock_step b18 h979
    have b20 : selbergScaledBlock 100000000 960 20 = 847297 := selbergScaledBlock_step b19 h980
    have b21 : selbergScaledBlock 100000000 960 21 = 847297 := selbergScaledBlock_step b20 h981
    have b22 : selbergScaledBlock 100000000 960 22 = 847297 := selbergScaledBlock_step b21 h982
    have b23 : selbergScaledBlock 100000000 960 23 = 949129 := selbergScaledBlock_step b22 h983
    have b24 : selbergScaledBlock 100000000 960 24 = 949129 := selbergScaledBlock_step b23 h984
    have b25 : selbergScaledBlock 100000000 960 25 = 1076680 := selbergScaledBlock_step b24 h985
    have b26 : selbergScaledBlock 100000000 960 26 = 1076680 := selbergScaledBlock_step b25 h986
    have b27 : selbergScaledBlock 100000000 960 27 = 1257839 := selbergScaledBlock_step b26 h987
    have b28 : selbergScaledBlock 100000000 960 28 = 1257839 := selbergScaledBlock_step b27 h988
    have b29 : selbergScaledBlock 100000000 960 29 = 1366064 := selbergScaledBlock_step b28 h989
    have b30 : selbergScaledBlock 100000000 960 30 = 1366064 := selbergScaledBlock_step b29 h990
    have b31 : selbergScaledBlock 100000000 960 31 = 1467074 := selbergScaledBlock_step b30 h991
    have b32 : selbergScaledBlock 100000000 960 32 = 1467074 := selbergScaledBlock_step b31 h992
    exact b32
  ·
    have h993 : selbergScaledTerm 100000000 993 = 151515 := by
      rw [selbergScaledTerm_of_factors _ _ [3,331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h994 : selbergScaledTerm 100000000 994 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h995 : selbergScaledTerm 100000000 995 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [5,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h996 : selbergScaledTerm 100000000 996 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h997 : selbergScaledTerm 100000000 997 = 100401 := by
      rw [selbergScaledTerm_of_factors _ _ [997] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h998 : selbergScaledTerm 100000000 998 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h999 : selbergScaledTerm 100000000 999 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1000 : selbergScaledTerm 100000000 1000 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1001 : selbergScaledTerm 100000000 1001 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1002 : selbergScaledTerm 100000000 1002 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1003 : selbergScaledTerm 100000000 1003 = 107758 := by
      rw [selbergScaledTerm_of_factors _ _ [17,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1004 : selbergScaledTerm 100000000 1004 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1005 : selbergScaledTerm 100000000 1005 = 189393 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1006 : selbergScaledTerm 100000000 1006 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1007 : selbergScaledTerm 100000000 1007 = 106837 := by
      rw [selbergScaledTerm_of_factors _ _ [19,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1008 : selbergScaledTerm 100000000 1008 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1009 : selbergScaledTerm 100000000 1009 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [1009] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1010 : selbergScaledTerm 100000000 1010 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1011 : selbergScaledTerm 100000000 1011 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [3,337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1012 : selbergScaledTerm 100000000 1012 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1013 : selbergScaledTerm 100000000 1013 = 98814 := by
      rw [selbergScaledTerm_of_factors _ _ [1013] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1014 : selbergScaledTerm 100000000 1014 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1015 : selbergScaledTerm 100000000 1015 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1016 : selbergScaledTerm 100000000 1016 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1017 : selbergScaledTerm 100000000 1017 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1018 : selbergScaledTerm 100000000 1018 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1019 : selbergScaledTerm 100000000 1019 = 98231 := by
      rw [selbergScaledTerm_of_factors _ _ [1019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1020 : selbergScaledTerm 100000000 1020 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1021 : selbergScaledTerm 100000000 1021 = 98039 := by
      rw [selbergScaledTerm_of_factors _ _ [1021] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1022 : selbergScaledTerm 100000000 1022 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1023 : selbergScaledTerm 100000000 1023 = 166666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1024 : selbergScaledTerm 100000000 1024 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 992 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 992 1 = 151515 := selbergScaledBlock_step b0 h993
    have b2 : selbergScaledBlock 100000000 992 2 = 151515 := selbergScaledBlock_step b1 h994
    have b3 : selbergScaledBlock 100000000 992 3 = 277777 := selbergScaledBlock_step b2 h995
    have b4 : selbergScaledBlock 100000000 992 4 = 277777 := selbergScaledBlock_step b3 h996
    have b5 : selbergScaledBlock 100000000 992 5 = 378178 := selbergScaledBlock_step b4 h997
    have b6 : selbergScaledBlock 100000000 992 6 = 378178 := selbergScaledBlock_step b5 h998
    have b7 : selbergScaledBlock 100000000 992 7 = 378178 := selbergScaledBlock_step b6 h999
    have b8 : selbergScaledBlock 100000000 992 8 = 378178 := selbergScaledBlock_step b7 h1000
    have b9 : selbergScaledBlock 100000000 992 9 = 517066 := selbergScaledBlock_step b8 h1001
    have b10 : selbergScaledBlock 100000000 992 10 = 517066 := selbergScaledBlock_step b9 h1002
    have b11 : selbergScaledBlock 100000000 992 11 = 624824 := selbergScaledBlock_step b10 h1003
    have b12 : selbergScaledBlock 100000000 992 12 = 624824 := selbergScaledBlock_step b11 h1004
    have b13 : selbergScaledBlock 100000000 992 13 = 814217 := selbergScaledBlock_step b12 h1005
    have b14 : selbergScaledBlock 100000000 992 14 = 814217 := selbergScaledBlock_step b13 h1006
    have b15 : selbergScaledBlock 100000000 992 15 = 921054 := selbergScaledBlock_step b14 h1007
    have b16 : selbergScaledBlock 100000000 992 16 = 921054 := selbergScaledBlock_step b15 h1008
    have b17 : selbergScaledBlock 100000000 992 17 = 1020260 := selbergScaledBlock_step b16 h1009
    have b18 : selbergScaledBlock 100000000 992 18 = 1020260 := selbergScaledBlock_step b17 h1010
    have b19 : selbergScaledBlock 100000000 992 19 = 1169069 := selbergScaledBlock_step b18 h1011
    have b20 : selbergScaledBlock 100000000 992 20 = 1169069 := selbergScaledBlock_step b19 h1012
    have b21 : selbergScaledBlock 100000000 992 21 = 1267883 := selbergScaledBlock_step b20 h1013
    have b22 : selbergScaledBlock 100000000 992 22 = 1267883 := selbergScaledBlock_step b21 h1014
    have b23 : selbergScaledBlock 100000000 992 23 = 1416692 := selbergScaledBlock_step b22 h1015
    have b24 : selbergScaledBlock 100000000 992 24 = 1416692 := selbergScaledBlock_step b23 h1016
    have b25 : selbergScaledBlock 100000000 992 25 = 1416692 := selbergScaledBlock_step b24 h1017
    have b26 : selbergScaledBlock 100000000 992 26 = 1416692 := selbergScaledBlock_step b25 h1018
    have b27 : selbergScaledBlock 100000000 992 27 = 1514923 := selbergScaledBlock_step b26 h1019
    have b28 : selbergScaledBlock 100000000 992 28 = 1514923 := selbergScaledBlock_step b27 h1020
    have b29 : selbergScaledBlock 100000000 992 29 = 1612962 := selbergScaledBlock_step b28 h1021
    have b30 : selbergScaledBlock 100000000 992 30 = 1612962 := selbergScaledBlock_step b29 h1022
    have b31 : selbergScaledBlock 100000000 992 31 = 1779628 := selbergScaledBlock_step b30 h1023
    have b32 : selbergScaledBlock 100000000 992 32 = 1779628 := selbergScaledBlock_step b31 h1024
    exact b32
  ·
    have h1025 : selbergScaledTerm 100000000 1025 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1026 : selbergScaledTerm 100000000 1026 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1027 : selbergScaledTerm 100000000 1027 = 106837 := by
      rw [selbergScaledTerm_of_factors _ _ [13,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1028 : selbergScaledTerm 100000000 1028 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1029 : selbergScaledTerm 100000000 1029 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1030 : selbergScaledTerm 100000000 1030 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1031 : selbergScaledTerm 100000000 1031 = 97087 := by
      rw [selbergScaledTerm_of_factors _ _ [1031] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 1024 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1024 1 = 0 := selbergScaledBlock_step b0 h1025
    have b2 : selbergScaledBlock 100000000 1024 2 = 0 := selbergScaledBlock_step b1 h1026
    have b3 : selbergScaledBlock 100000000 1024 3 = 106837 := selbergScaledBlock_step b2 h1027
    have b4 : selbergScaledBlock 100000000 1024 4 = 106837 := selbergScaledBlock_step b3 h1028
    have b5 : selbergScaledBlock 100000000 1024 5 = 106837 := selbergScaledBlock_step b4 h1029
    have b6 : selbergScaledBlock 100000000 1024 6 = 106837 := selbergScaledBlock_step b5 h1030
    have b7 : selbergScaledBlock 100000000 1024 7 = 203924 := selbergScaledBlock_step b6 h1031
    exact b7
  ·
    have h1032 : selbergScaledTerm 100000000 1032 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1033 : selbergScaledTerm 100000000 1033 = 96899 := by
      rw [selbergScaledTerm_of_factors _ _ [1033] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1034 : selbergScaledTerm 100000000 1034 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1035 : selbergScaledTerm 100000000 1035 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1036 : selbergScaledTerm 100000000 1036 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1037 : selbergScaledTerm 100000000 1037 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [17,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1038 : selbergScaledTerm 100000000 1038 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1039 : selbergScaledTerm 100000000 1039 = 96339 := by
      rw [selbergScaledTerm_of_factors _ _ [1039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1040 : selbergScaledTerm 100000000 1040 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1041 : selbergScaledTerm 100000000 1041 = 144508 := by
      rw [selbergScaledTerm_of_factors _ _ [3,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1042 : selbergScaledTerm 100000000 1042 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1043 : selbergScaledTerm 100000000 1043 = 112612 := by
      rw [selbergScaledTerm_of_factors _ _ [7,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1044 : selbergScaledTerm 100000000 1044 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1045 : selbergScaledTerm 100000000 1045 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1046 : selbergScaledTerm 100000000 1046 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1047 : selbergScaledTerm 100000000 1047 = 143678 := by
      rw [selbergScaledTerm_of_factors _ _ [3,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1048 : selbergScaledTerm 100000000 1048 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1049 : selbergScaledTerm 100000000 1049 = 95419 := by
      rw [selbergScaledTerm_of_factors _ _ [1049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1050 : selbergScaledTerm 100000000 1050 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1051 : selbergScaledTerm 100000000 1051 = 95238 := by
      rw [selbergScaledTerm_of_factors _ _ [1051] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1052 : selbergScaledTerm 100000000 1052 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1053 : selbergScaledTerm 100000000 1053 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1054 : selbergScaledTerm 100000000 1054 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1055 : selbergScaledTerm 100000000 1055 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [5,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1056 : selbergScaledTerm 100000000 1056 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1031 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1031 1 = 0 := selbergScaledBlock_step b0 h1032
    have b2 : selbergScaledBlock 100000000 1031 2 = 96899 := selbergScaledBlock_step b1 h1033
    have b3 : selbergScaledBlock 100000000 1031 3 = 96899 := selbergScaledBlock_step b2 h1034
    have b4 : selbergScaledBlock 100000000 1031 4 = 96899 := selbergScaledBlock_step b3 h1035
    have b5 : selbergScaledBlock 100000000 1031 5 = 96899 := selbergScaledBlock_step b4 h1036
    have b6 : selbergScaledBlock 100000000 1031 6 = 201065 := selbergScaledBlock_step b5 h1037
    have b7 : selbergScaledBlock 100000000 1031 7 = 201065 := selbergScaledBlock_step b6 h1038
    have b8 : selbergScaledBlock 100000000 1031 8 = 297404 := selbergScaledBlock_step b7 h1039
    have b9 : selbergScaledBlock 100000000 1031 9 = 297404 := selbergScaledBlock_step b8 h1040
    have b10 : selbergScaledBlock 100000000 1031 10 = 441912 := selbergScaledBlock_step b9 h1041
    have b11 : selbergScaledBlock 100000000 1031 11 = 441912 := selbergScaledBlock_step b10 h1042
    have b12 : selbergScaledBlock 100000000 1031 12 = 554524 := selbergScaledBlock_step b11 h1043
    have b13 : selbergScaledBlock 100000000 1031 13 = 554524 := selbergScaledBlock_step b12 h1044
    have b14 : selbergScaledBlock 100000000 1031 14 = 693412 := selbergScaledBlock_step b13 h1045
    have b15 : selbergScaledBlock 100000000 1031 15 = 693412 := selbergScaledBlock_step b14 h1046
    have b16 : selbergScaledBlock 100000000 1031 16 = 837090 := selbergScaledBlock_step b15 h1047
    have b17 : selbergScaledBlock 100000000 1031 17 = 837090 := selbergScaledBlock_step b16 h1048
    have b18 : selbergScaledBlock 100000000 1031 18 = 932509 := selbergScaledBlock_step b17 h1049
    have b19 : selbergScaledBlock 100000000 1031 19 = 932509 := selbergScaledBlock_step b18 h1050
    have b20 : selbergScaledBlock 100000000 1031 20 = 1027747 := selbergScaledBlock_step b19 h1051
    have b21 : selbergScaledBlock 100000000 1031 21 = 1027747 := selbergScaledBlock_step b20 h1052
    have b22 : selbergScaledBlock 100000000 1031 22 = 1027747 := selbergScaledBlock_step b21 h1053
    have b23 : selbergScaledBlock 100000000 1031 23 = 1027747 := selbergScaledBlock_step b22 h1054
    have b24 : selbergScaledBlock 100000000 1031 24 = 1146794 := selbergScaledBlock_step b23 h1055
    have b25 : selbergScaledBlock 100000000 1031 25 = 1146794 := selbergScaledBlock_step b24 h1056
    exact b25
  ·
    have h1057 : selbergScaledTerm 100000000 1057 = 111111 := by
      rw [selbergScaledTerm_of_factors _ _ [7,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1058 : selbergScaledTerm 100000000 1058 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1059 : selbergScaledTerm 100000000 1059 = 142045 := by
      rw [selbergScaledTerm_of_factors _ _ [3,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1060 : selbergScaledTerm 100000000 1060 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1061 : selbergScaledTerm 100000000 1061 = 94339 := by
      rw [selbergScaledTerm_of_factors _ _ [1061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1062 : selbergScaledTerm 100000000 1062 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1063 : selbergScaledTerm 100000000 1063 = 94161 := by
      rw [selbergScaledTerm_of_factors _ _ [1063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1064 : selbergScaledTerm 100000000 1064 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1065 : selbergScaledTerm 100000000 1065 = 178571 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1066 : selbergScaledTerm 100000000 1066 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1067 : selbergScaledTerm 100000000 1067 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [11,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1068 : selbergScaledTerm 100000000 1068 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1069 : selbergScaledTerm 100000000 1069 = 93632 := by
      rw [selbergScaledTerm_of_factors _ _ [1069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1070 : selbergScaledTerm 100000000 1070 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1071 : selbergScaledTerm 100000000 1071 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1072 : selbergScaledTerm 100000000 1072 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1073 : selbergScaledTerm 100000000 1073 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [29,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1074 : selbergScaledTerm 100000000 1074 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1075 : selbergScaledTerm 100000000 1075 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1076 : selbergScaledTerm 100000000 1076 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1077 : selbergScaledTerm 100000000 1077 = 139664 := by
      rw [selbergScaledTerm_of_factors _ _ [3,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1078 : selbergScaledTerm 100000000 1078 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1079 : selbergScaledTerm 100000000 1079 = 101626 := by
      rw [selbergScaledTerm_of_factors _ _ [13,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1080 : selbergScaledTerm 100000000 1080 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1081 : selbergScaledTerm 100000000 1081 = 98814 := by
      rw [selbergScaledTerm_of_factors _ _ [23,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1082 : selbergScaledTerm 100000000 1082 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1083 : selbergScaledTerm 100000000 1083 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1084 : selbergScaledTerm 100000000 1084 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1085 : selbergScaledTerm 100000000 1085 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1086 : selbergScaledTerm 100000000 1086 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1087 : selbergScaledTerm 100000000 1087 = 92081 := by
      rw [selbergScaledTerm_of_factors _ _ [1087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1088 : selbergScaledTerm 100000000 1088 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1056 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1056 1 = 111111 := selbergScaledBlock_step b0 h1057
    have b2 : selbergScaledBlock 100000000 1056 2 = 111111 := selbergScaledBlock_step b1 h1058
    have b3 : selbergScaledBlock 100000000 1056 3 = 253156 := selbergScaledBlock_step b2 h1059
    have b4 : selbergScaledBlock 100000000 1056 4 = 253156 := selbergScaledBlock_step b3 h1060
    have b5 : selbergScaledBlock 100000000 1056 5 = 347495 := selbergScaledBlock_step b4 h1061
    have b6 : selbergScaledBlock 100000000 1056 6 = 347495 := selbergScaledBlock_step b5 h1062
    have b7 : selbergScaledBlock 100000000 1056 7 = 441656 := selbergScaledBlock_step b6 h1063
    have b8 : selbergScaledBlock 100000000 1056 8 = 441656 := selbergScaledBlock_step b7 h1064
    have b9 : selbergScaledBlock 100000000 1056 9 = 620227 := selbergScaledBlock_step b8 h1065
    have b10 : selbergScaledBlock 100000000 1056 10 = 620227 := selbergScaledBlock_step b9 h1066
    have b11 : selbergScaledBlock 100000000 1056 11 = 724393 := selbergScaledBlock_step b10 h1067
    have b12 : selbergScaledBlock 100000000 1056 12 = 724393 := selbergScaledBlock_step b11 h1068
    have b13 : selbergScaledBlock 100000000 1056 13 = 818025 := selbergScaledBlock_step b12 h1069
    have b14 : selbergScaledBlock 100000000 1056 14 = 818025 := selbergScaledBlock_step b13 h1070
    have b15 : selbergScaledBlock 100000000 1056 15 = 818025 := selbergScaledBlock_step b14 h1071
    have b16 : selbergScaledBlock 100000000 1056 16 = 818025 := selbergScaledBlock_step b15 h1072
    have b17 : selbergScaledBlock 100000000 1056 17 = 917231 := selbergScaledBlock_step b16 h1073
    have b18 : selbergScaledBlock 100000000 1056 18 = 917231 := selbergScaledBlock_step b17 h1074
    have b19 : selbergScaledBlock 100000000 1056 19 = 917231 := selbergScaledBlock_step b18 h1075
    have b20 : selbergScaledBlock 100000000 1056 20 = 917231 := selbergScaledBlock_step b19 h1076
    have b21 : selbergScaledBlock 100000000 1056 21 = 1056895 := selbergScaledBlock_step b20 h1077
    have b22 : selbergScaledBlock 100000000 1056 22 = 1056895 := selbergScaledBlock_step b21 h1078
    have b23 : selbergScaledBlock 100000000 1056 23 = 1158521 := selbergScaledBlock_step b22 h1079
    have b24 : selbergScaledBlock 100000000 1056 24 = 1158521 := selbergScaledBlock_step b23 h1080
    have b25 : selbergScaledBlock 100000000 1056 25 = 1257335 := selbergScaledBlock_step b24 h1081
    have b26 : selbergScaledBlock 100000000 1056 26 = 1257335 := selbergScaledBlock_step b25 h1082
    have b27 : selbergScaledBlock 100000000 1056 27 = 1257335 := selbergScaledBlock_step b26 h1083
    have b28 : selbergScaledBlock 100000000 1056 28 = 1257335 := selbergScaledBlock_step b27 h1084
    have b29 : selbergScaledBlock 100000000 1056 29 = 1396223 := selbergScaledBlock_step b28 h1085
    have b30 : selbergScaledBlock 100000000 1056 30 = 1396223 := selbergScaledBlock_step b29 h1086
    have b31 : selbergScaledBlock 100000000 1056 31 = 1488304 := selbergScaledBlock_step b30 h1087
    have b32 : selbergScaledBlock 100000000 1056 32 = 1488304 := selbergScaledBlock_step b31 h1088
    exact b32
  ·
    have h1089 : selbergScaledTerm 100000000 1089 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1090 : selbergScaledTerm 100000000 1090 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1091 : selbergScaledTerm 100000000 1091 = 91743 := by
      rw [selbergScaledTerm_of_factors _ _ [1091] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1092 : selbergScaledTerm 100000000 1092 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1093 : selbergScaledTerm 100000000 1093 = 91575 := by
      rw [selbergScaledTerm_of_factors _ _ [1093] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1094 : selbergScaledTerm 100000000 1094 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1095 : selbergScaledTerm 100000000 1095 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1096 : selbergScaledTerm 100000000 1096 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1097 : selbergScaledTerm 100000000 1097 = 91240 := by
      rw [selbergScaledTerm_of_factors _ _ [1097] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1098 : selbergScaledTerm 100000000 1098 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1099 : selbergScaledTerm 100000000 1099 = 106837 := by
      rw [selbergScaledTerm_of_factors _ _ [7,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1100 : selbergScaledTerm 100000000 1100 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1101 : selbergScaledTerm 100000000 1101 = 136612 := by
      rw [selbergScaledTerm_of_factors _ _ [3,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1102 : selbergScaledTerm 100000000 1102 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1103 : selbergScaledTerm 100000000 1103 = 90744 := by
      rw [selbergScaledTerm_of_factors _ _ [1103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1104 : selbergScaledTerm 100000000 1104 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1105 : selbergScaledTerm 100000000 1105 = 130208 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1106 : selbergScaledTerm 100000000 1106 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1107 : selbergScaledTerm 100000000 1107 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1108 : selbergScaledTerm 100000000 1108 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1109 : selbergScaledTerm 100000000 1109 = 90252 := by
      rw [selbergScaledTerm_of_factors _ _ [1109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1110 : selbergScaledTerm 100000000 1110 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1111 : selbergScaledTerm 100000000 1111 = 100000 := by
      rw [selbergScaledTerm_of_factors _ _ [11,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1112 : selbergScaledTerm 100000000 1112 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1113 : selbergScaledTerm 100000000 1113 = 160256 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1114 : selbergScaledTerm 100000000 1114 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1115 : selbergScaledTerm 100000000 1115 = 112612 := by
      rw [selbergScaledTerm_of_factors _ _ [5,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1116 : selbergScaledTerm 100000000 1116 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1117 : selbergScaledTerm 100000000 1117 = 89605 := by
      rw [selbergScaledTerm_of_factors _ _ [1117] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1118 : selbergScaledTerm 100000000 1118 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1119 : selbergScaledTerm 100000000 1119 = 134408 := by
      rw [selbergScaledTerm_of_factors _ _ [3,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1120 : selbergScaledTerm 100000000 1120 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1088 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1088 1 = 0 := selbergScaledBlock_step b0 h1089
    have b2 : selbergScaledBlock 100000000 1088 2 = 0 := selbergScaledBlock_step b1 h1090
    have b3 : selbergScaledBlock 100000000 1088 3 = 91743 := selbergScaledBlock_step b2 h1091
    have b4 : selbergScaledBlock 100000000 1088 4 = 91743 := selbergScaledBlock_step b3 h1092
    have b5 : selbergScaledBlock 100000000 1088 5 = 183318 := selbergScaledBlock_step b4 h1093
    have b6 : selbergScaledBlock 100000000 1088 6 = 183318 := selbergScaledBlock_step b5 h1094
    have b7 : selbergScaledBlock 100000000 1088 7 = 356929 := selbergScaledBlock_step b6 h1095
    have b8 : selbergScaledBlock 100000000 1088 8 = 356929 := selbergScaledBlock_step b7 h1096
    have b9 : selbergScaledBlock 100000000 1088 9 = 448169 := selbergScaledBlock_step b8 h1097
    have b10 : selbergScaledBlock 100000000 1088 10 = 448169 := selbergScaledBlock_step b9 h1098
    have b11 : selbergScaledBlock 100000000 1088 11 = 555006 := selbergScaledBlock_step b10 h1099
    have b12 : selbergScaledBlock 100000000 1088 12 = 555006 := selbergScaledBlock_step b11 h1100
    have b13 : selbergScaledBlock 100000000 1088 13 = 691618 := selbergScaledBlock_step b12 h1101
    have b14 : selbergScaledBlock 100000000 1088 14 = 691618 := selbergScaledBlock_step b13 h1102
    have b15 : selbergScaledBlock 100000000 1088 15 = 782362 := selbergScaledBlock_step b14 h1103
    have b16 : selbergScaledBlock 100000000 1088 16 = 782362 := selbergScaledBlock_step b15 h1104
    have b17 : selbergScaledBlock 100000000 1088 17 = 912570 := selbergScaledBlock_step b16 h1105
    have b18 : selbergScaledBlock 100000000 1088 18 = 912570 := selbergScaledBlock_step b17 h1106
    have b19 : selbergScaledBlock 100000000 1088 19 = 912570 := selbergScaledBlock_step b18 h1107
    have b20 : selbergScaledBlock 100000000 1088 20 = 912570 := selbergScaledBlock_step b19 h1108
    have b21 : selbergScaledBlock 100000000 1088 21 = 1002822 := selbergScaledBlock_step b20 h1109
    have b22 : selbergScaledBlock 100000000 1088 22 = 1002822 := selbergScaledBlock_step b21 h1110
    have b23 : selbergScaledBlock 100000000 1088 23 = 1102822 := selbergScaledBlock_step b22 h1111
    have b24 : selbergScaledBlock 100000000 1088 24 = 1102822 := selbergScaledBlock_step b23 h1112
    have b25 : selbergScaledBlock 100000000 1088 25 = 1263078 := selbergScaledBlock_step b24 h1113
    have b26 : selbergScaledBlock 100000000 1088 26 = 1263078 := selbergScaledBlock_step b25 h1114
    have b27 : selbergScaledBlock 100000000 1088 27 = 1375690 := selbergScaledBlock_step b26 h1115
    have b28 : selbergScaledBlock 100000000 1088 28 = 1375690 := selbergScaledBlock_step b27 h1116
    have b29 : selbergScaledBlock 100000000 1088 29 = 1465295 := selbergScaledBlock_step b28 h1117
    have b30 : selbergScaledBlock 100000000 1088 30 = 1465295 := selbergScaledBlock_step b29 h1118
    have b31 : selbergScaledBlock 100000000 1088 31 = 1599703 := selbergScaledBlock_step b30 h1119
    have b32 : selbergScaledBlock 100000000 1088 32 = 1599703 := selbergScaledBlock_step b31 h1120
    exact b32
  ·
    have h1121 : selbergScaledTerm 100000000 1121 = 95785 := by
      rw [selbergScaledTerm_of_factors _ _ [19,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1122 : selbergScaledTerm 100000000 1122 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1123 : selbergScaledTerm 100000000 1123 = 89126 := by
      rw [selbergScaledTerm_of_factors _ _ [1123] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1124 : selbergScaledTerm 100000000 1124 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1125 : selbergScaledTerm 100000000 1125 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1126 : selbergScaledTerm 100000000 1126 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1127 : selbergScaledTerm 100000000 1127 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1128 : selbergScaledTerm 100000000 1128 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1129 : selbergScaledTerm 100000000 1129 = 88652 := by
      rw [selbergScaledTerm_of_factors _ _ [1129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1130 : selbergScaledTerm 100000000 1130 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1131 : selbergScaledTerm 100000000 1131 = 148809 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1132 : selbergScaledTerm 100000000 1132 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1133 : selbergScaledTerm 100000000 1133 = 98039 := by
      rw [selbergScaledTerm_of_factors _ _ [11,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1134 : selbergScaledTerm 100000000 1134 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1135 : selbergScaledTerm 100000000 1135 = 110619 := by
      rw [selbergScaledTerm_of_factors _ _ [5,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1136 : selbergScaledTerm 100000000 1136 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1137 : selbergScaledTerm 100000000 1137 = 132275 := by
      rw [selbergScaledTerm_of_factors _ _ [3,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1138 : selbergScaledTerm 100000000 1138 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1139 : selbergScaledTerm 100000000 1139 = 94696 := by
      rw [selbergScaledTerm_of_factors _ _ [17,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1140 : selbergScaledTerm 100000000 1140 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1141 : selbergScaledTerm 100000000 1141 = 102880 := by
      rw [selbergScaledTerm_of_factors _ _ [7,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1142 : selbergScaledTerm 100000000 1142 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1143 : selbergScaledTerm 100000000 1143 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1144 : selbergScaledTerm 100000000 1144 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1145 : selbergScaledTerm 100000000 1145 = 109649 := by
      rw [selbergScaledTerm_of_factors _ _ [5,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1146 : selbergScaledTerm 100000000 1146 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1147 : selbergScaledTerm 100000000 1147 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [31,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1148 : selbergScaledTerm 100000000 1148 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1149 : selbergScaledTerm 100000000 1149 = 130890 := by
      rw [selbergScaledTerm_of_factors _ _ [3,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1150 : selbergScaledTerm 100000000 1150 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1151 : selbergScaledTerm 100000000 1151 = 86956 := by
      rw [selbergScaledTerm_of_factors _ _ [1151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1152 : selbergScaledTerm 100000000 1152 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1120 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1120 1 = 95785 := selbergScaledBlock_step b0 h1121
    have b2 : selbergScaledBlock 100000000 1120 2 = 95785 := selbergScaledBlock_step b1 h1122
    have b3 : selbergScaledBlock 100000000 1120 3 = 184911 := selbergScaledBlock_step b2 h1123
    have b4 : selbergScaledBlock 100000000 1120 4 = 184911 := selbergScaledBlock_step b3 h1124
    have b5 : selbergScaledBlock 100000000 1120 5 = 184911 := selbergScaledBlock_step b4 h1125
    have b6 : selbergScaledBlock 100000000 1120 6 = 184911 := selbergScaledBlock_step b5 h1126
    have b7 : selbergScaledBlock 100000000 1120 7 = 184911 := selbergScaledBlock_step b6 h1127
    have b8 : selbergScaledBlock 100000000 1120 8 = 184911 := selbergScaledBlock_step b7 h1128
    have b9 : selbergScaledBlock 100000000 1120 9 = 273563 := selbergScaledBlock_step b8 h1129
    have b10 : selbergScaledBlock 100000000 1120 10 = 273563 := selbergScaledBlock_step b9 h1130
    have b11 : selbergScaledBlock 100000000 1120 11 = 422372 := selbergScaledBlock_step b10 h1131
    have b12 : selbergScaledBlock 100000000 1120 12 = 422372 := selbergScaledBlock_step b11 h1132
    have b13 : selbergScaledBlock 100000000 1120 13 = 520411 := selbergScaledBlock_step b12 h1133
    have b14 : selbergScaledBlock 100000000 1120 14 = 520411 := selbergScaledBlock_step b13 h1134
    have b15 : selbergScaledBlock 100000000 1120 15 = 631030 := selbergScaledBlock_step b14 h1135
    have b16 : selbergScaledBlock 100000000 1120 16 = 631030 := selbergScaledBlock_step b15 h1136
    have b17 : selbergScaledBlock 100000000 1120 17 = 763305 := selbergScaledBlock_step b16 h1137
    have b18 : selbergScaledBlock 100000000 1120 18 = 763305 := selbergScaledBlock_step b17 h1138
    have b19 : selbergScaledBlock 100000000 1120 19 = 858001 := selbergScaledBlock_step b18 h1139
    have b20 : selbergScaledBlock 100000000 1120 20 = 858001 := selbergScaledBlock_step b19 h1140
    have b21 : selbergScaledBlock 100000000 1120 21 = 960881 := selbergScaledBlock_step b20 h1141
    have b22 : selbergScaledBlock 100000000 1120 22 = 960881 := selbergScaledBlock_step b21 h1142
    have b23 : selbergScaledBlock 100000000 1120 23 = 960881 := selbergScaledBlock_step b22 h1143
    have b24 : selbergScaledBlock 100000000 1120 24 = 960881 := selbergScaledBlock_step b23 h1144
    have b25 : selbergScaledBlock 100000000 1120 25 = 1070530 := selbergScaledBlock_step b24 h1145
    have b26 : selbergScaledBlock 100000000 1120 26 = 1070530 := selbergScaledBlock_step b25 h1146
    have b27 : selbergScaledBlock 100000000 1120 27 = 1163122 := selbergScaledBlock_step b26 h1147
    have b28 : selbergScaledBlock 100000000 1120 28 = 1163122 := selbergScaledBlock_step b27 h1148
    have b29 : selbergScaledBlock 100000000 1120 29 = 1294012 := selbergScaledBlock_step b28 h1149
    have b30 : selbergScaledBlock 100000000 1120 30 = 1294012 := selbergScaledBlock_step b29 h1150
    have b31 : selbergScaledBlock 100000000 1120 31 = 1380968 := selbergScaledBlock_step b30 h1151
    have b32 : selbergScaledBlock 100000000 1120 32 = 1380968 := selbergScaledBlock_step b31 h1152
    exact b32

end Subcubic.SelbergFinite
