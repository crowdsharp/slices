import Subcubic.Wheel210FinitePart10

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_11 :
    wheelScaledBlock 100000000 1024 64 = 1470010 ∧
    wheelScaledBlock 100000000 1088 32 = 645159 ∧
    wheelScaledBlock 100000000 1120 32 = 645846 ∧
    wheelScaledBlock 100000000 1152 64 = 1229917 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1025 : wheelScaledTerm 100000000 1025 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1026 : wheelScaledTerm 100000000 1026 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1027 : wheelScaledTerm 100000000 1027 = 106837 := by
      rw [wheelScaledTerm_of_factors _ _ [13,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1028 : wheelScaledTerm 100000000 1028 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1029 : wheelScaledTerm 100000000 1029 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1030 : wheelScaledTerm 100000000 1030 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1031 : wheelScaledTerm 100000000 1031 = 97087 := by
      rw [wheelScaledTerm_of_factors _ _ [1031] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1032 : wheelScaledTerm 100000000 1032 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1033 : wheelScaledTerm 100000000 1033 = 96899 := by
      rw [wheelScaledTerm_of_factors _ _ [1033] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1034 : wheelScaledTerm 100000000 1034 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1035 : wheelScaledTerm 100000000 1035 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1036 : wheelScaledTerm 100000000 1036 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1037 : wheelScaledTerm 100000000 1037 = 104166 := by
      rw [wheelScaledTerm_of_factors _ _ [17,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1038 : wheelScaledTerm 100000000 1038 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1039 : wheelScaledTerm 100000000 1039 = 96339 := by
      rw [wheelScaledTerm_of_factors _ _ [1039] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1040 : wheelScaledTerm 100000000 1040 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1041 : wheelScaledTerm 100000000 1041 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1042 : wheelScaledTerm 100000000 1042 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1043 : wheelScaledTerm 100000000 1043 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1044 : wheelScaledTerm 100000000 1044 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1045 : wheelScaledTerm 100000000 1045 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1046 : wheelScaledTerm 100000000 1046 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1047 : wheelScaledTerm 100000000 1047 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1048 : wheelScaledTerm 100000000 1048 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1049 : wheelScaledTerm 100000000 1049 = 95419 := by
      rw [wheelScaledTerm_of_factors _ _ [1049] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1050 : wheelScaledTerm 100000000 1050 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1051 : wheelScaledTerm 100000000 1051 = 95238 := by
      rw [wheelScaledTerm_of_factors _ _ [1051] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1052 : wheelScaledTerm 100000000 1052 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1053 : wheelScaledTerm 100000000 1053 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1054 : wheelScaledTerm 100000000 1054 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1055 : wheelScaledTerm 100000000 1055 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1056 : wheelScaledTerm 100000000 1056 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1057 : wheelScaledTerm 100000000 1057 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1058 : wheelScaledTerm 100000000 1058 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1059 : wheelScaledTerm 100000000 1059 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1060 : wheelScaledTerm 100000000 1060 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1061 : wheelScaledTerm 100000000 1061 = 94339 := by
      rw [wheelScaledTerm_of_factors _ _ [1061] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1062 : wheelScaledTerm 100000000 1062 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1063 : wheelScaledTerm 100000000 1063 = 94161 := by
      rw [wheelScaledTerm_of_factors _ _ [1063] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1064 : wheelScaledTerm 100000000 1064 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1065 : wheelScaledTerm 100000000 1065 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1066 : wheelScaledTerm 100000000 1066 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1067 : wheelScaledTerm 100000000 1067 = 104166 := by
      rw [wheelScaledTerm_of_factors _ _ [11,97] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1068 : wheelScaledTerm 100000000 1068 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1069 : wheelScaledTerm 100000000 1069 = 93632 := by
      rw [wheelScaledTerm_of_factors _ _ [1069] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1070 : wheelScaledTerm 100000000 1070 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1071 : wheelScaledTerm 100000000 1071 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1072 : wheelScaledTerm 100000000 1072 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1073 : wheelScaledTerm 100000000 1073 = 99206 := by
      rw [wheelScaledTerm_of_factors _ _ [29,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1074 : wheelScaledTerm 100000000 1074 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1075 : wheelScaledTerm 100000000 1075 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1076 : wheelScaledTerm 100000000 1076 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1077 : wheelScaledTerm 100000000 1077 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1078 : wheelScaledTerm 100000000 1078 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1079 : wheelScaledTerm 100000000 1079 = 101626 := by
      rw [wheelScaledTerm_of_factors _ _ [13,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1080 : wheelScaledTerm 100000000 1080 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1081 : wheelScaledTerm 100000000 1081 = 98814 := by
      rw [wheelScaledTerm_of_factors _ _ [23,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1082 : wheelScaledTerm 100000000 1082 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1083 : wheelScaledTerm 100000000 1083 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1084 : wheelScaledTerm 100000000 1084 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1085 : wheelScaledTerm 100000000 1085 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1086 : wheelScaledTerm 100000000 1086 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1087 : wheelScaledTerm 100000000 1087 = 92081 := by
      rw [wheelScaledTerm_of_factors _ _ [1087] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1088 : wheelScaledTerm 100000000 1088 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1024 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1024 1 = 0 := wheelScaledBlock_step b0 h1025
    have b2 : wheelScaledBlock 100000000 1024 2 = 0 := wheelScaledBlock_step b1 h1026
    have b3 : wheelScaledBlock 100000000 1024 3 = 106837 := wheelScaledBlock_step b2 h1027
    have b4 : wheelScaledBlock 100000000 1024 4 = 106837 := wheelScaledBlock_step b3 h1028
    have b5 : wheelScaledBlock 100000000 1024 5 = 106837 := wheelScaledBlock_step b4 h1029
    have b6 : wheelScaledBlock 100000000 1024 6 = 106837 := wheelScaledBlock_step b5 h1030
    have b7 : wheelScaledBlock 100000000 1024 7 = 203924 := wheelScaledBlock_step b6 h1031
    have b8 : wheelScaledBlock 100000000 1024 8 = 203924 := wheelScaledBlock_step b7 h1032
    have b9 : wheelScaledBlock 100000000 1024 9 = 300823 := wheelScaledBlock_step b8 h1033
    have b10 : wheelScaledBlock 100000000 1024 10 = 300823 := wheelScaledBlock_step b9 h1034
    have b11 : wheelScaledBlock 100000000 1024 11 = 300823 := wheelScaledBlock_step b10 h1035
    have b12 : wheelScaledBlock 100000000 1024 12 = 300823 := wheelScaledBlock_step b11 h1036
    have b13 : wheelScaledBlock 100000000 1024 13 = 404989 := wheelScaledBlock_step b12 h1037
    have b14 : wheelScaledBlock 100000000 1024 14 = 404989 := wheelScaledBlock_step b13 h1038
    have b15 : wheelScaledBlock 100000000 1024 15 = 501328 := wheelScaledBlock_step b14 h1039
    have b16 : wheelScaledBlock 100000000 1024 16 = 501328 := wheelScaledBlock_step b15 h1040
    have b17 : wheelScaledBlock 100000000 1024 17 = 501328 := wheelScaledBlock_step b16 h1041
    have b18 : wheelScaledBlock 100000000 1024 18 = 501328 := wheelScaledBlock_step b17 h1042
    have b19 : wheelScaledBlock 100000000 1024 19 = 501328 := wheelScaledBlock_step b18 h1043
    have b20 : wheelScaledBlock 100000000 1024 20 = 501328 := wheelScaledBlock_step b19 h1044
    have b21 : wheelScaledBlock 100000000 1024 21 = 501328 := wheelScaledBlock_step b20 h1045
    have b22 : wheelScaledBlock 100000000 1024 22 = 501328 := wheelScaledBlock_step b21 h1046
    have b23 : wheelScaledBlock 100000000 1024 23 = 501328 := wheelScaledBlock_step b22 h1047
    have b24 : wheelScaledBlock 100000000 1024 24 = 501328 := wheelScaledBlock_step b23 h1048
    have b25 : wheelScaledBlock 100000000 1024 25 = 596747 := wheelScaledBlock_step b24 h1049
    have b26 : wheelScaledBlock 100000000 1024 26 = 596747 := wheelScaledBlock_step b25 h1050
    have b27 : wheelScaledBlock 100000000 1024 27 = 691985 := wheelScaledBlock_step b26 h1051
    have b28 : wheelScaledBlock 100000000 1024 28 = 691985 := wheelScaledBlock_step b27 h1052
    have b29 : wheelScaledBlock 100000000 1024 29 = 691985 := wheelScaledBlock_step b28 h1053
    have b30 : wheelScaledBlock 100000000 1024 30 = 691985 := wheelScaledBlock_step b29 h1054
    have b31 : wheelScaledBlock 100000000 1024 31 = 691985 := wheelScaledBlock_step b30 h1055
    have b32 : wheelScaledBlock 100000000 1024 32 = 691985 := wheelScaledBlock_step b31 h1056
    have b33 : wheelScaledBlock 100000000 1024 33 = 691985 := wheelScaledBlock_step b32 h1057
    have b34 : wheelScaledBlock 100000000 1024 34 = 691985 := wheelScaledBlock_step b33 h1058
    have b35 : wheelScaledBlock 100000000 1024 35 = 691985 := wheelScaledBlock_step b34 h1059
    have b36 : wheelScaledBlock 100000000 1024 36 = 691985 := wheelScaledBlock_step b35 h1060
    have b37 : wheelScaledBlock 100000000 1024 37 = 786324 := wheelScaledBlock_step b36 h1061
    have b38 : wheelScaledBlock 100000000 1024 38 = 786324 := wheelScaledBlock_step b37 h1062
    have b39 : wheelScaledBlock 100000000 1024 39 = 880485 := wheelScaledBlock_step b38 h1063
    have b40 : wheelScaledBlock 100000000 1024 40 = 880485 := wheelScaledBlock_step b39 h1064
    have b41 : wheelScaledBlock 100000000 1024 41 = 880485 := wheelScaledBlock_step b40 h1065
    have b42 : wheelScaledBlock 100000000 1024 42 = 880485 := wheelScaledBlock_step b41 h1066
    have b43 : wheelScaledBlock 100000000 1024 43 = 984651 := wheelScaledBlock_step b42 h1067
    have b44 : wheelScaledBlock 100000000 1024 44 = 984651 := wheelScaledBlock_step b43 h1068
    have b45 : wheelScaledBlock 100000000 1024 45 = 1078283 := wheelScaledBlock_step b44 h1069
    have b46 : wheelScaledBlock 100000000 1024 46 = 1078283 := wheelScaledBlock_step b45 h1070
    have b47 : wheelScaledBlock 100000000 1024 47 = 1078283 := wheelScaledBlock_step b46 h1071
    have b48 : wheelScaledBlock 100000000 1024 48 = 1078283 := wheelScaledBlock_step b47 h1072
    have b49 : wheelScaledBlock 100000000 1024 49 = 1177489 := wheelScaledBlock_step b48 h1073
    have b50 : wheelScaledBlock 100000000 1024 50 = 1177489 := wheelScaledBlock_step b49 h1074
    have b51 : wheelScaledBlock 100000000 1024 51 = 1177489 := wheelScaledBlock_step b50 h1075
    have b52 : wheelScaledBlock 100000000 1024 52 = 1177489 := wheelScaledBlock_step b51 h1076
    have b53 : wheelScaledBlock 100000000 1024 53 = 1177489 := wheelScaledBlock_step b52 h1077
    have b54 : wheelScaledBlock 100000000 1024 54 = 1177489 := wheelScaledBlock_step b53 h1078
    have b55 : wheelScaledBlock 100000000 1024 55 = 1279115 := wheelScaledBlock_step b54 h1079
    have b56 : wheelScaledBlock 100000000 1024 56 = 1279115 := wheelScaledBlock_step b55 h1080
    have b57 : wheelScaledBlock 100000000 1024 57 = 1377929 := wheelScaledBlock_step b56 h1081
    have b58 : wheelScaledBlock 100000000 1024 58 = 1377929 := wheelScaledBlock_step b57 h1082
    have b59 : wheelScaledBlock 100000000 1024 59 = 1377929 := wheelScaledBlock_step b58 h1083
    have b60 : wheelScaledBlock 100000000 1024 60 = 1377929 := wheelScaledBlock_step b59 h1084
    have b61 : wheelScaledBlock 100000000 1024 61 = 1377929 := wheelScaledBlock_step b60 h1085
    have b62 : wheelScaledBlock 100000000 1024 62 = 1377929 := wheelScaledBlock_step b61 h1086
    have b63 : wheelScaledBlock 100000000 1024 63 = 1470010 := wheelScaledBlock_step b62 h1087
    have b64 : wheelScaledBlock 100000000 1024 64 = 1470010 := wheelScaledBlock_step b63 h1088
    exact b64
  ·
    have h1089 : wheelScaledTerm 100000000 1089 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1090 : wheelScaledTerm 100000000 1090 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1091 : wheelScaledTerm 100000000 1091 = 91743 := by
      rw [wheelScaledTerm_of_factors _ _ [1091] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1092 : wheelScaledTerm 100000000 1092 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1093 : wheelScaledTerm 100000000 1093 = 91575 := by
      rw [wheelScaledTerm_of_factors _ _ [1093] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1094 : wheelScaledTerm 100000000 1094 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1095 : wheelScaledTerm 100000000 1095 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1096 : wheelScaledTerm 100000000 1096 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1097 : wheelScaledTerm 100000000 1097 = 91240 := by
      rw [wheelScaledTerm_of_factors _ _ [1097] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1098 : wheelScaledTerm 100000000 1098 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1099 : wheelScaledTerm 100000000 1099 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1100 : wheelScaledTerm 100000000 1100 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1101 : wheelScaledTerm 100000000 1101 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1102 : wheelScaledTerm 100000000 1102 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1103 : wheelScaledTerm 100000000 1103 = 90744 := by
      rw [wheelScaledTerm_of_factors _ _ [1103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1104 : wheelScaledTerm 100000000 1104 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1105 : wheelScaledTerm 100000000 1105 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1106 : wheelScaledTerm 100000000 1106 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1107 : wheelScaledTerm 100000000 1107 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1108 : wheelScaledTerm 100000000 1108 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1109 : wheelScaledTerm 100000000 1109 = 90252 := by
      rw [wheelScaledTerm_of_factors _ _ [1109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1110 : wheelScaledTerm 100000000 1110 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1111 : wheelScaledTerm 100000000 1111 = 100000 := by
      rw [wheelScaledTerm_of_factors _ _ [11,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1112 : wheelScaledTerm 100000000 1112 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1113 : wheelScaledTerm 100000000 1113 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1114 : wheelScaledTerm 100000000 1114 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1115 : wheelScaledTerm 100000000 1115 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1116 : wheelScaledTerm 100000000 1116 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1117 : wheelScaledTerm 100000000 1117 = 89605 := by
      rw [wheelScaledTerm_of_factors _ _ [1117] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1118 : wheelScaledTerm 100000000 1118 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1119 : wheelScaledTerm 100000000 1119 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1120 : wheelScaledTerm 100000000 1120 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1088 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1088 1 = 0 := wheelScaledBlock_step b0 h1089
    have b2 : wheelScaledBlock 100000000 1088 2 = 0 := wheelScaledBlock_step b1 h1090
    have b3 : wheelScaledBlock 100000000 1088 3 = 91743 := wheelScaledBlock_step b2 h1091
    have b4 : wheelScaledBlock 100000000 1088 4 = 91743 := wheelScaledBlock_step b3 h1092
    have b5 : wheelScaledBlock 100000000 1088 5 = 183318 := wheelScaledBlock_step b4 h1093
    have b6 : wheelScaledBlock 100000000 1088 6 = 183318 := wheelScaledBlock_step b5 h1094
    have b7 : wheelScaledBlock 100000000 1088 7 = 183318 := wheelScaledBlock_step b6 h1095
    have b8 : wheelScaledBlock 100000000 1088 8 = 183318 := wheelScaledBlock_step b7 h1096
    have b9 : wheelScaledBlock 100000000 1088 9 = 274558 := wheelScaledBlock_step b8 h1097
    have b10 : wheelScaledBlock 100000000 1088 10 = 274558 := wheelScaledBlock_step b9 h1098
    have b11 : wheelScaledBlock 100000000 1088 11 = 274558 := wheelScaledBlock_step b10 h1099
    have b12 : wheelScaledBlock 100000000 1088 12 = 274558 := wheelScaledBlock_step b11 h1100
    have b13 : wheelScaledBlock 100000000 1088 13 = 274558 := wheelScaledBlock_step b12 h1101
    have b14 : wheelScaledBlock 100000000 1088 14 = 274558 := wheelScaledBlock_step b13 h1102
    have b15 : wheelScaledBlock 100000000 1088 15 = 365302 := wheelScaledBlock_step b14 h1103
    have b16 : wheelScaledBlock 100000000 1088 16 = 365302 := wheelScaledBlock_step b15 h1104
    have b17 : wheelScaledBlock 100000000 1088 17 = 365302 := wheelScaledBlock_step b16 h1105
    have b18 : wheelScaledBlock 100000000 1088 18 = 365302 := wheelScaledBlock_step b17 h1106
    have b19 : wheelScaledBlock 100000000 1088 19 = 365302 := wheelScaledBlock_step b18 h1107
    have b20 : wheelScaledBlock 100000000 1088 20 = 365302 := wheelScaledBlock_step b19 h1108
    have b21 : wheelScaledBlock 100000000 1088 21 = 455554 := wheelScaledBlock_step b20 h1109
    have b22 : wheelScaledBlock 100000000 1088 22 = 455554 := wheelScaledBlock_step b21 h1110
    have b23 : wheelScaledBlock 100000000 1088 23 = 555554 := wheelScaledBlock_step b22 h1111
    have b24 : wheelScaledBlock 100000000 1088 24 = 555554 := wheelScaledBlock_step b23 h1112
    have b25 : wheelScaledBlock 100000000 1088 25 = 555554 := wheelScaledBlock_step b24 h1113
    have b26 : wheelScaledBlock 100000000 1088 26 = 555554 := wheelScaledBlock_step b25 h1114
    have b27 : wheelScaledBlock 100000000 1088 27 = 555554 := wheelScaledBlock_step b26 h1115
    have b28 : wheelScaledBlock 100000000 1088 28 = 555554 := wheelScaledBlock_step b27 h1116
    have b29 : wheelScaledBlock 100000000 1088 29 = 645159 := wheelScaledBlock_step b28 h1117
    have b30 : wheelScaledBlock 100000000 1088 30 = 645159 := wheelScaledBlock_step b29 h1118
    have b31 : wheelScaledBlock 100000000 1088 31 = 645159 := wheelScaledBlock_step b30 h1119
    have b32 : wheelScaledBlock 100000000 1088 32 = 645159 := wheelScaledBlock_step b31 h1120
    exact b32
  ·
    have h1121 : wheelScaledTerm 100000000 1121 = 95785 := by
      rw [wheelScaledTerm_of_factors _ _ [19,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1122 : wheelScaledTerm 100000000 1122 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1123 : wheelScaledTerm 100000000 1123 = 89126 := by
      rw [wheelScaledTerm_of_factors _ _ [1123] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1124 : wheelScaledTerm 100000000 1124 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1125 : wheelScaledTerm 100000000 1125 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1126 : wheelScaledTerm 100000000 1126 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1127 : wheelScaledTerm 100000000 1127 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1128 : wheelScaledTerm 100000000 1128 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1129 : wheelScaledTerm 100000000 1129 = 88652 := by
      rw [wheelScaledTerm_of_factors _ _ [1129] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1130 : wheelScaledTerm 100000000 1130 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1131 : wheelScaledTerm 100000000 1131 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1132 : wheelScaledTerm 100000000 1132 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1133 : wheelScaledTerm 100000000 1133 = 98039 := by
      rw [wheelScaledTerm_of_factors _ _ [11,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1134 : wheelScaledTerm 100000000 1134 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1135 : wheelScaledTerm 100000000 1135 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1136 : wheelScaledTerm 100000000 1136 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1137 : wheelScaledTerm 100000000 1137 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1138 : wheelScaledTerm 100000000 1138 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1139 : wheelScaledTerm 100000000 1139 = 94696 := by
      rw [wheelScaledTerm_of_factors _ _ [17,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1140 : wheelScaledTerm 100000000 1140 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1141 : wheelScaledTerm 100000000 1141 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1142 : wheelScaledTerm 100000000 1142 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1143 : wheelScaledTerm 100000000 1143 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1144 : wheelScaledTerm 100000000 1144 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1145 : wheelScaledTerm 100000000 1145 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1146 : wheelScaledTerm 100000000 1146 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1147 : wheelScaledTerm 100000000 1147 = 92592 := by
      rw [wheelScaledTerm_of_factors _ _ [31,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1148 : wheelScaledTerm 100000000 1148 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1149 : wheelScaledTerm 100000000 1149 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1150 : wheelScaledTerm 100000000 1150 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1151 : wheelScaledTerm 100000000 1151 = 86956 := by
      rw [wheelScaledTerm_of_factors _ _ [1151] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1152 : wheelScaledTerm 100000000 1152 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1120 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1120 1 = 95785 := wheelScaledBlock_step b0 h1121
    have b2 : wheelScaledBlock 100000000 1120 2 = 95785 := wheelScaledBlock_step b1 h1122
    have b3 : wheelScaledBlock 100000000 1120 3 = 184911 := wheelScaledBlock_step b2 h1123
    have b4 : wheelScaledBlock 100000000 1120 4 = 184911 := wheelScaledBlock_step b3 h1124
    have b5 : wheelScaledBlock 100000000 1120 5 = 184911 := wheelScaledBlock_step b4 h1125
    have b6 : wheelScaledBlock 100000000 1120 6 = 184911 := wheelScaledBlock_step b5 h1126
    have b7 : wheelScaledBlock 100000000 1120 7 = 184911 := wheelScaledBlock_step b6 h1127
    have b8 : wheelScaledBlock 100000000 1120 8 = 184911 := wheelScaledBlock_step b7 h1128
    have b9 : wheelScaledBlock 100000000 1120 9 = 273563 := wheelScaledBlock_step b8 h1129
    have b10 : wheelScaledBlock 100000000 1120 10 = 273563 := wheelScaledBlock_step b9 h1130
    have b11 : wheelScaledBlock 100000000 1120 11 = 273563 := wheelScaledBlock_step b10 h1131
    have b12 : wheelScaledBlock 100000000 1120 12 = 273563 := wheelScaledBlock_step b11 h1132
    have b13 : wheelScaledBlock 100000000 1120 13 = 371602 := wheelScaledBlock_step b12 h1133
    have b14 : wheelScaledBlock 100000000 1120 14 = 371602 := wheelScaledBlock_step b13 h1134
    have b15 : wheelScaledBlock 100000000 1120 15 = 371602 := wheelScaledBlock_step b14 h1135
    have b16 : wheelScaledBlock 100000000 1120 16 = 371602 := wheelScaledBlock_step b15 h1136
    have b17 : wheelScaledBlock 100000000 1120 17 = 371602 := wheelScaledBlock_step b16 h1137
    have b18 : wheelScaledBlock 100000000 1120 18 = 371602 := wheelScaledBlock_step b17 h1138
    have b19 : wheelScaledBlock 100000000 1120 19 = 466298 := wheelScaledBlock_step b18 h1139
    have b20 : wheelScaledBlock 100000000 1120 20 = 466298 := wheelScaledBlock_step b19 h1140
    have b21 : wheelScaledBlock 100000000 1120 21 = 466298 := wheelScaledBlock_step b20 h1141
    have b22 : wheelScaledBlock 100000000 1120 22 = 466298 := wheelScaledBlock_step b21 h1142
    have b23 : wheelScaledBlock 100000000 1120 23 = 466298 := wheelScaledBlock_step b22 h1143
    have b24 : wheelScaledBlock 100000000 1120 24 = 466298 := wheelScaledBlock_step b23 h1144
    have b25 : wheelScaledBlock 100000000 1120 25 = 466298 := wheelScaledBlock_step b24 h1145
    have b26 : wheelScaledBlock 100000000 1120 26 = 466298 := wheelScaledBlock_step b25 h1146
    have b27 : wheelScaledBlock 100000000 1120 27 = 558890 := wheelScaledBlock_step b26 h1147
    have b28 : wheelScaledBlock 100000000 1120 28 = 558890 := wheelScaledBlock_step b27 h1148
    have b29 : wheelScaledBlock 100000000 1120 29 = 558890 := wheelScaledBlock_step b28 h1149
    have b30 : wheelScaledBlock 100000000 1120 30 = 558890 := wheelScaledBlock_step b29 h1150
    have b31 : wheelScaledBlock 100000000 1120 31 = 645846 := wheelScaledBlock_step b30 h1151
    have b32 : wheelScaledBlock 100000000 1120 32 = 645846 := wheelScaledBlock_step b31 h1152
    exact b32
  ·
    have h1153 : wheelScaledTerm 100000000 1153 = 86805 := by
      rw [wheelScaledTerm_of_factors _ _ [1153] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1154 : wheelScaledTerm 100000000 1154 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1155 : wheelScaledTerm 100000000 1155 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1156 : wheelScaledTerm 100000000 1156 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1157 : wheelScaledTerm 100000000 1157 = 94696 := by
      rw [wheelScaledTerm_of_factors _ _ [13,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1158 : wheelScaledTerm 100000000 1158 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1159 : wheelScaledTerm 100000000 1159 = 92592 := by
      rw [wheelScaledTerm_of_factors _ _ [19,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1160 : wheelScaledTerm 100000000 1160 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1161 : wheelScaledTerm 100000000 1161 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1162 : wheelScaledTerm 100000000 1162 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1163 : wheelScaledTerm 100000000 1163 = 86058 := by
      rw [wheelScaledTerm_of_factors _ _ [1163] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1164 : wheelScaledTerm 100000000 1164 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1165 : wheelScaledTerm 100000000 1165 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1166 : wheelScaledTerm 100000000 1166 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1167 : wheelScaledTerm 100000000 1167 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1168 : wheelScaledTerm 100000000 1168 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1169 : wheelScaledTerm 100000000 1169 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1170 : wheelScaledTerm 100000000 1170 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1171 : wheelScaledTerm 100000000 1171 = 85470 := by
      rw [wheelScaledTerm_of_factors _ _ [1171] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1172 : wheelScaledTerm 100000000 1172 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1173 : wheelScaledTerm 100000000 1173 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1174 : wheelScaledTerm 100000000 1174 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1175 : wheelScaledTerm 100000000 1175 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1176 : wheelScaledTerm 100000000 1176 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1177 : wheelScaledTerm 100000000 1177 = 94339 := by
      rw [wheelScaledTerm_of_factors _ _ [11,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1178 : wheelScaledTerm 100000000 1178 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1179 : wheelScaledTerm 100000000 1179 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1180 : wheelScaledTerm 100000000 1180 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1181 : wheelScaledTerm 100000000 1181 = 84745 := by
      rw [wheelScaledTerm_of_factors _ _ [1181] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1182 : wheelScaledTerm 100000000 1182 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1183 : wheelScaledTerm 100000000 1183 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1184 : wheelScaledTerm 100000000 1184 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1185 : wheelScaledTerm 100000000 1185 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1186 : wheelScaledTerm 100000000 1186 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1187 : wheelScaledTerm 100000000 1187 = 84317 := by
      rw [wheelScaledTerm_of_factors _ _ [1187] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1188 : wheelScaledTerm 100000000 1188 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1189 : wheelScaledTerm 100000000 1189 = 89285 := by
      rw [wheelScaledTerm_of_factors _ _ [29,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1190 : wheelScaledTerm 100000000 1190 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1191 : wheelScaledTerm 100000000 1191 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1192 : wheelScaledTerm 100000000 1192 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1193 : wheelScaledTerm 100000000 1193 = 83892 := by
      rw [wheelScaledTerm_of_factors _ _ [1193] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1194 : wheelScaledTerm 100000000 1194 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1195 : wheelScaledTerm 100000000 1195 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1196 : wheelScaledTerm 100000000 1196 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1197 : wheelScaledTerm 100000000 1197 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1198 : wheelScaledTerm 100000000 1198 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1199 : wheelScaledTerm 100000000 1199 = 92592 := by
      rw [wheelScaledTerm_of_factors _ _ [11,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1200 : wheelScaledTerm 100000000 1200 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1201 : wheelScaledTerm 100000000 1201 = 83333 := by
      rw [wheelScaledTerm_of_factors _ _ [1201] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1202 : wheelScaledTerm 100000000 1202 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1203 : wheelScaledTerm 100000000 1203 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1204 : wheelScaledTerm 100000000 1204 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1205 : wheelScaledTerm 100000000 1205 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1206 : wheelScaledTerm 100000000 1206 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1207 : wheelScaledTerm 100000000 1207 = 89285 := by
      rw [wheelScaledTerm_of_factors _ _ [17,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1208 : wheelScaledTerm 100000000 1208 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1209 : wheelScaledTerm 100000000 1209 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1210 : wheelScaledTerm 100000000 1210 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1211 : wheelScaledTerm 100000000 1211 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1212 : wheelScaledTerm 100000000 1212 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1213 : wheelScaledTerm 100000000 1213 = 82508 := by
      rw [wheelScaledTerm_of_factors _ _ [1213] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1214 : wheelScaledTerm 100000000 1214 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1215 : wheelScaledTerm 100000000 1215 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1216 : wheelScaledTerm 100000000 1216 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1152 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1152 1 = 86805 := wheelScaledBlock_step b0 h1153
    have b2 : wheelScaledBlock 100000000 1152 2 = 86805 := wheelScaledBlock_step b1 h1154
    have b3 : wheelScaledBlock 100000000 1152 3 = 86805 := wheelScaledBlock_step b2 h1155
    have b4 : wheelScaledBlock 100000000 1152 4 = 86805 := wheelScaledBlock_step b3 h1156
    have b5 : wheelScaledBlock 100000000 1152 5 = 181501 := wheelScaledBlock_step b4 h1157
    have b6 : wheelScaledBlock 100000000 1152 6 = 181501 := wheelScaledBlock_step b5 h1158
    have b7 : wheelScaledBlock 100000000 1152 7 = 274093 := wheelScaledBlock_step b6 h1159
    have b8 : wheelScaledBlock 100000000 1152 8 = 274093 := wheelScaledBlock_step b7 h1160
    have b9 : wheelScaledBlock 100000000 1152 9 = 274093 := wheelScaledBlock_step b8 h1161
    have b10 : wheelScaledBlock 100000000 1152 10 = 274093 := wheelScaledBlock_step b9 h1162
    have b11 : wheelScaledBlock 100000000 1152 11 = 360151 := wheelScaledBlock_step b10 h1163
    have b12 : wheelScaledBlock 100000000 1152 12 = 360151 := wheelScaledBlock_step b11 h1164
    have b13 : wheelScaledBlock 100000000 1152 13 = 360151 := wheelScaledBlock_step b12 h1165
    have b14 : wheelScaledBlock 100000000 1152 14 = 360151 := wheelScaledBlock_step b13 h1166
    have b15 : wheelScaledBlock 100000000 1152 15 = 360151 := wheelScaledBlock_step b14 h1167
    have b16 : wheelScaledBlock 100000000 1152 16 = 360151 := wheelScaledBlock_step b15 h1168
    have b17 : wheelScaledBlock 100000000 1152 17 = 360151 := wheelScaledBlock_step b16 h1169
    have b18 : wheelScaledBlock 100000000 1152 18 = 360151 := wheelScaledBlock_step b17 h1170
    have b19 : wheelScaledBlock 100000000 1152 19 = 445621 := wheelScaledBlock_step b18 h1171
    have b20 : wheelScaledBlock 100000000 1152 20 = 445621 := wheelScaledBlock_step b19 h1172
    have b21 : wheelScaledBlock 100000000 1152 21 = 445621 := wheelScaledBlock_step b20 h1173
    have b22 : wheelScaledBlock 100000000 1152 22 = 445621 := wheelScaledBlock_step b21 h1174
    have b23 : wheelScaledBlock 100000000 1152 23 = 445621 := wheelScaledBlock_step b22 h1175
    have b24 : wheelScaledBlock 100000000 1152 24 = 445621 := wheelScaledBlock_step b23 h1176
    have b25 : wheelScaledBlock 100000000 1152 25 = 539960 := wheelScaledBlock_step b24 h1177
    have b26 : wheelScaledBlock 100000000 1152 26 = 539960 := wheelScaledBlock_step b25 h1178
    have b27 : wheelScaledBlock 100000000 1152 27 = 539960 := wheelScaledBlock_step b26 h1179
    have b28 : wheelScaledBlock 100000000 1152 28 = 539960 := wheelScaledBlock_step b27 h1180
    have b29 : wheelScaledBlock 100000000 1152 29 = 624705 := wheelScaledBlock_step b28 h1181
    have b30 : wheelScaledBlock 100000000 1152 30 = 624705 := wheelScaledBlock_step b29 h1182
    have b31 : wheelScaledBlock 100000000 1152 31 = 624705 := wheelScaledBlock_step b30 h1183
    have b32 : wheelScaledBlock 100000000 1152 32 = 624705 := wheelScaledBlock_step b31 h1184
    have b33 : wheelScaledBlock 100000000 1152 33 = 624705 := wheelScaledBlock_step b32 h1185
    have b34 : wheelScaledBlock 100000000 1152 34 = 624705 := wheelScaledBlock_step b33 h1186
    have b35 : wheelScaledBlock 100000000 1152 35 = 709022 := wheelScaledBlock_step b34 h1187
    have b36 : wheelScaledBlock 100000000 1152 36 = 709022 := wheelScaledBlock_step b35 h1188
    have b37 : wheelScaledBlock 100000000 1152 37 = 798307 := wheelScaledBlock_step b36 h1189
    have b38 : wheelScaledBlock 100000000 1152 38 = 798307 := wheelScaledBlock_step b37 h1190
    have b39 : wheelScaledBlock 100000000 1152 39 = 798307 := wheelScaledBlock_step b38 h1191
    have b40 : wheelScaledBlock 100000000 1152 40 = 798307 := wheelScaledBlock_step b39 h1192
    have b41 : wheelScaledBlock 100000000 1152 41 = 882199 := wheelScaledBlock_step b40 h1193
    have b42 : wheelScaledBlock 100000000 1152 42 = 882199 := wheelScaledBlock_step b41 h1194
    have b43 : wheelScaledBlock 100000000 1152 43 = 882199 := wheelScaledBlock_step b42 h1195
    have b44 : wheelScaledBlock 100000000 1152 44 = 882199 := wheelScaledBlock_step b43 h1196
    have b45 : wheelScaledBlock 100000000 1152 45 = 882199 := wheelScaledBlock_step b44 h1197
    have b46 : wheelScaledBlock 100000000 1152 46 = 882199 := wheelScaledBlock_step b45 h1198
    have b47 : wheelScaledBlock 100000000 1152 47 = 974791 := wheelScaledBlock_step b46 h1199
    have b48 : wheelScaledBlock 100000000 1152 48 = 974791 := wheelScaledBlock_step b47 h1200
    have b49 : wheelScaledBlock 100000000 1152 49 = 1058124 := wheelScaledBlock_step b48 h1201
    have b50 : wheelScaledBlock 100000000 1152 50 = 1058124 := wheelScaledBlock_step b49 h1202
    have b51 : wheelScaledBlock 100000000 1152 51 = 1058124 := wheelScaledBlock_step b50 h1203
    have b52 : wheelScaledBlock 100000000 1152 52 = 1058124 := wheelScaledBlock_step b51 h1204
    have b53 : wheelScaledBlock 100000000 1152 53 = 1058124 := wheelScaledBlock_step b52 h1205
    have b54 : wheelScaledBlock 100000000 1152 54 = 1058124 := wheelScaledBlock_step b53 h1206
    have b55 : wheelScaledBlock 100000000 1152 55 = 1147409 := wheelScaledBlock_step b54 h1207
    have b56 : wheelScaledBlock 100000000 1152 56 = 1147409 := wheelScaledBlock_step b55 h1208
    have b57 : wheelScaledBlock 100000000 1152 57 = 1147409 := wheelScaledBlock_step b56 h1209
    have b58 : wheelScaledBlock 100000000 1152 58 = 1147409 := wheelScaledBlock_step b57 h1210
    have b59 : wheelScaledBlock 100000000 1152 59 = 1147409 := wheelScaledBlock_step b58 h1211
    have b60 : wheelScaledBlock 100000000 1152 60 = 1147409 := wheelScaledBlock_step b59 h1212
    have b61 : wheelScaledBlock 100000000 1152 61 = 1229917 := wheelScaledBlock_step b60 h1213
    have b62 : wheelScaledBlock 100000000 1152 62 = 1229917 := wheelScaledBlock_step b61 h1214
    have b63 : wheelScaledBlock 100000000 1152 63 = 1229917 := wheelScaledBlock_step b62 h1215
    have b64 : wheelScaledBlock 100000000 1152 64 = 1229917 := wheelScaledBlock_step b63 h1216
    exact b64

end Subcubic.Wheel210.Finite
