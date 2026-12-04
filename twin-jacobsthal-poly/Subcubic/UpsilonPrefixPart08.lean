import Subcubic.UpsilonPrefixPart06

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_08 :
    upsilonUpperBlock 100000000 1120 32 = 1856054600 ∧
    upsilonUpperBlock 100000000 1152 32 = 1969801650 ∧
    upsilonUpperBlock 100000000 1184 32 = 2147090142 ∧
    upsilonUpperBlock 100000000 1216 32 = 2196052209 ∧
    upsilonUpperBlock 100000000 1248 32 = 1765327047 ∧
    upsilonUpperBlock 100000000 1280 18 = 1239389424 ∧
    upsilonUpperBlock 100000000 1298 14 = 923810767 ∧
    upsilonUpperBlock 100000000 1312 32 = 1760057275 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1121 : upsilonUpperTerm 100000000 1121 = 114942529 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1122 : upsilonUpperTerm 100000000 1122 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1123 : upsilonUpperTerm 100000000 1123 = 100178254 := by
      rw [upsilonUpperTerm_of_factors _ _ [1123] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1124 : upsilonUpperTerm 100000000 1124 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1125 : upsilonUpperTerm 100000000 1125 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1126 : upsilonUpperTerm 100000000 1126 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1127 : upsilonUpperTerm 100000000 1127 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1128 : upsilonUpperTerm 100000000 1128 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1129 : upsilonUpperTerm 100000000 1129 = 100177305 := by
      rw [upsilonUpperTerm_of_factors _ _ [1129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1130 : upsilonUpperTerm 100000000 1130 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1131 : upsilonUpperTerm 100000000 1131 = 250000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1132 : upsilonUpperTerm 100000000 1132 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1133 : upsilonUpperTerm 100000000 1133 = 122352942 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1134 : upsilonUpperTerm 100000000 1134 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1135 : upsilonUpperTerm 100000000 1135 = 151327434 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1136 : upsilonUpperTerm 100000000 1136 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1137 : upsilonUpperTerm 100000000 1137 = 201058202 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1138 : upsilonUpperTerm 100000000 1138 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1139 : upsilonUpperTerm 100000000 1139 = 115909091 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1140 : upsilonUpperTerm 100000000 1140 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1141 : upsilonUpperTerm 100000000 1141 = 134979424 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1142 : upsilonUpperTerm 100000000 1142 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1143 : upsilonUpperTerm 100000000 1143 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1144 : upsilonUpperTerm 100000000 1144 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1145 : upsilonUpperTerm 100000000 1145 = 151315790 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1146 : upsilonUpperTerm 100000000 1146 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1147 : upsilonUpperTerm 100000000 1147 = 112592593 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1148 : upsilonUpperTerm 100000000 1148 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1149 : upsilonUpperTerm 100000000 1149 = 201047121 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1150 : upsilonUpperTerm 100000000 1150 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1151 : upsilonUpperTerm 100000000 1151 = 100173914 := by
      rw [upsilonUpperTerm_of_factors _ _ [1151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1152 : upsilonUpperTerm 100000000 1152 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1120 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1120 1 = 114942529 := upsilonUpperBlock_step b0 h1121
    have b2 : upsilonUpperBlock 100000000 1120 2 = 114942529 := upsilonUpperBlock_step b1 h1122
    have b3 : upsilonUpperBlock 100000000 1120 3 = 215120783 := upsilonUpperBlock_step b2 h1123
    have b4 : upsilonUpperBlock 100000000 1120 4 = 215120783 := upsilonUpperBlock_step b3 h1124
    have b5 : upsilonUpperBlock 100000000 1120 5 = 215120783 := upsilonUpperBlock_step b4 h1125
    have b6 : upsilonUpperBlock 100000000 1120 6 = 215120783 := upsilonUpperBlock_step b5 h1126
    have b7 : upsilonUpperBlock 100000000 1120 7 = 215120783 := upsilonUpperBlock_step b6 h1127
    have b8 : upsilonUpperBlock 100000000 1120 8 = 215120783 := upsilonUpperBlock_step b7 h1128
    have b9 : upsilonUpperBlock 100000000 1120 9 = 315298088 := upsilonUpperBlock_step b8 h1129
    have b10 : upsilonUpperBlock 100000000 1120 10 = 315298088 := upsilonUpperBlock_step b9 h1130
    have b11 : upsilonUpperBlock 100000000 1120 11 = 565298089 := upsilonUpperBlock_step b10 h1131
    have b12 : upsilonUpperBlock 100000000 1120 12 = 565298089 := upsilonUpperBlock_step b11 h1132
    have b13 : upsilonUpperBlock 100000000 1120 13 = 687651031 := upsilonUpperBlock_step b12 h1133
    have b14 : upsilonUpperBlock 100000000 1120 14 = 687651031 := upsilonUpperBlock_step b13 h1134
    have b15 : upsilonUpperBlock 100000000 1120 15 = 838978465 := upsilonUpperBlock_step b14 h1135
    have b16 : upsilonUpperBlock 100000000 1120 16 = 838978465 := upsilonUpperBlock_step b15 h1136
    have b17 : upsilonUpperBlock 100000000 1120 17 = 1040036667 := upsilonUpperBlock_step b16 h1137
    have b18 : upsilonUpperBlock 100000000 1120 18 = 1040036667 := upsilonUpperBlock_step b17 h1138
    have b19 : upsilonUpperBlock 100000000 1120 19 = 1155945758 := upsilonUpperBlock_step b18 h1139
    have b20 : upsilonUpperBlock 100000000 1120 20 = 1155945758 := upsilonUpperBlock_step b19 h1140
    have b21 : upsilonUpperBlock 100000000 1120 21 = 1290925182 := upsilonUpperBlock_step b20 h1141
    have b22 : upsilonUpperBlock 100000000 1120 22 = 1290925182 := upsilonUpperBlock_step b21 h1142
    have b23 : upsilonUpperBlock 100000000 1120 23 = 1290925182 := upsilonUpperBlock_step b22 h1143
    have b24 : upsilonUpperBlock 100000000 1120 24 = 1290925182 := upsilonUpperBlock_step b23 h1144
    have b25 : upsilonUpperBlock 100000000 1120 25 = 1442240972 := upsilonUpperBlock_step b24 h1145
    have b26 : upsilonUpperBlock 100000000 1120 26 = 1442240972 := upsilonUpperBlock_step b25 h1146
    have b27 : upsilonUpperBlock 100000000 1120 27 = 1554833565 := upsilonUpperBlock_step b26 h1147
    have b28 : upsilonUpperBlock 100000000 1120 28 = 1554833565 := upsilonUpperBlock_step b27 h1148
    have b29 : upsilonUpperBlock 100000000 1120 29 = 1755880686 := upsilonUpperBlock_step b28 h1149
    have b30 : upsilonUpperBlock 100000000 1120 30 = 1755880686 := upsilonUpperBlock_step b29 h1150
    have b31 : upsilonUpperBlock 100000000 1120 31 = 1856054600 := upsilonUpperBlock_step b30 h1151
    have b32 : upsilonUpperBlock 100000000 1120 32 = 1856054600 := upsilonUpperBlock_step b31 h1152
    exact b32
  ·
    have h1153 : upsilonUpperTerm 100000000 1153 = 100173612 := by
      rw [upsilonUpperTerm_of_factors _ _ [1153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1154 : upsilonUpperTerm 100000000 1154 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1155 : upsilonUpperTerm 100000000 1155 = 480000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1156 : upsilonUpperTerm 100000000 1156 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1157 : upsilonUpperTerm 100000000 1157 = 119318182 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1158 : upsilonUpperTerm 100000000 1158 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1159 : upsilonUpperTerm 100000000 1159 = 114814815 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1160 : upsilonUpperTerm 100000000 1160 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1161 : upsilonUpperTerm 100000000 1161 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1162 : upsilonUpperTerm 100000000 1162 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1163 : upsilonUpperTerm 100000000 1163 = 100172118 := by
      rw [upsilonUpperTerm_of_factors _ _ [1163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1164 : upsilonUpperTerm 100000000 1164 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1165 : upsilonUpperTerm 100000000 1165 = 151293104 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1166 : upsilonUpperTerm 100000000 1166 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1167 : upsilonUpperTerm 100000000 1167 = 201030928 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1168 : upsilonUpperTerm 100000000 1168 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1169 : upsilonUpperTerm 100000000 1169 = 134939760 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1170 : upsilonUpperTerm 100000000 1170 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1171 : upsilonUpperTerm 100000000 1171 = 100170941 := by
      rw [upsilonUpperTerm_of_factors _ _ [1171] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1172 : upsilonUpperTerm 100000000 1172 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1173 : upsilonUpperTerm 100000000 1173 = 245454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1174 : upsilonUpperTerm 100000000 1174 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1175 : upsilonUpperTerm 100000000 1175 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1176 : upsilonUpperTerm 100000000 1176 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1177 : upsilonUpperTerm 100000000 1177 = 122264151 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1178 : upsilonUpperTerm 100000000 1178 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1179 : upsilonUpperTerm 100000000 1179 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1180 : upsilonUpperTerm 100000000 1180 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1181 : upsilonUpperTerm 100000000 1181 = 100169492 := by
      rw [upsilonUpperTerm_of_factors _ _ [1181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1182 : upsilonUpperTerm 100000000 1182 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1183 : upsilonUpperTerm 100000000 1183 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1184 : upsilonUpperTerm 100000000 1184 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1152 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1152 1 = 100173612 := upsilonUpperBlock_step b0 h1153
    have b2 : upsilonUpperBlock 100000000 1152 2 = 100173612 := upsilonUpperBlock_step b1 h1154
    have b3 : upsilonUpperBlock 100000000 1152 3 = 580173613 := upsilonUpperBlock_step b2 h1155
    have b4 : upsilonUpperBlock 100000000 1152 4 = 580173613 := upsilonUpperBlock_step b3 h1156
    have b5 : upsilonUpperBlock 100000000 1152 5 = 699491795 := upsilonUpperBlock_step b4 h1157
    have b6 : upsilonUpperBlock 100000000 1152 6 = 699491795 := upsilonUpperBlock_step b5 h1158
    have b7 : upsilonUpperBlock 100000000 1152 7 = 814306610 := upsilonUpperBlock_step b6 h1159
    have b8 : upsilonUpperBlock 100000000 1152 8 = 814306610 := upsilonUpperBlock_step b7 h1160
    have b9 : upsilonUpperBlock 100000000 1152 9 = 814306610 := upsilonUpperBlock_step b8 h1161
    have b10 : upsilonUpperBlock 100000000 1152 10 = 814306610 := upsilonUpperBlock_step b9 h1162
    have b11 : upsilonUpperBlock 100000000 1152 11 = 914478728 := upsilonUpperBlock_step b10 h1163
    have b12 : upsilonUpperBlock 100000000 1152 12 = 914478728 := upsilonUpperBlock_step b11 h1164
    have b13 : upsilonUpperBlock 100000000 1152 13 = 1065771832 := upsilonUpperBlock_step b12 h1165
    have b14 : upsilonUpperBlock 100000000 1152 14 = 1065771832 := upsilonUpperBlock_step b13 h1166
    have b15 : upsilonUpperBlock 100000000 1152 15 = 1266802760 := upsilonUpperBlock_step b14 h1167
    have b16 : upsilonUpperBlock 100000000 1152 16 = 1266802760 := upsilonUpperBlock_step b15 h1168
    have b17 : upsilonUpperBlock 100000000 1152 17 = 1401742520 := upsilonUpperBlock_step b16 h1169
    have b18 : upsilonUpperBlock 100000000 1152 18 = 1401742520 := upsilonUpperBlock_step b17 h1170
    have b19 : upsilonUpperBlock 100000000 1152 19 = 1501913461 := upsilonUpperBlock_step b18 h1171
    have b20 : upsilonUpperBlock 100000000 1152 20 = 1501913461 := upsilonUpperBlock_step b19 h1172
    have b21 : upsilonUpperBlock 100000000 1152 21 = 1747368007 := upsilonUpperBlock_step b20 h1173
    have b22 : upsilonUpperBlock 100000000 1152 22 = 1747368007 := upsilonUpperBlock_step b21 h1174
    have b23 : upsilonUpperBlock 100000000 1152 23 = 1747368007 := upsilonUpperBlock_step b22 h1175
    have b24 : upsilonUpperBlock 100000000 1152 24 = 1747368007 := upsilonUpperBlock_step b23 h1176
    have b25 : upsilonUpperBlock 100000000 1152 25 = 1869632158 := upsilonUpperBlock_step b24 h1177
    have b26 : upsilonUpperBlock 100000000 1152 26 = 1869632158 := upsilonUpperBlock_step b25 h1178
    have b27 : upsilonUpperBlock 100000000 1152 27 = 1869632158 := upsilonUpperBlock_step b26 h1179
    have b28 : upsilonUpperBlock 100000000 1152 28 = 1869632158 := upsilonUpperBlock_step b27 h1180
    have b29 : upsilonUpperBlock 100000000 1152 29 = 1969801650 := upsilonUpperBlock_step b28 h1181
    have b30 : upsilonUpperBlock 100000000 1152 30 = 1969801650 := upsilonUpperBlock_step b29 h1182
    have b31 : upsilonUpperBlock 100000000 1152 31 = 1969801650 := upsilonUpperBlock_step b30 h1183
    have b32 : upsilonUpperBlock 100000000 1152 32 = 1969801650 := upsilonUpperBlock_step b31 h1184
    exact b32
  ·
    have h1185 : upsilonUpperTerm 100000000 1185 = 307692308 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1186 : upsilonUpperTerm 100000000 1186 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1187 : upsilonUpperTerm 100000000 1187 = 100168635 := by
      rw [upsilonUpperTerm_of_factors _ _ [1187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1188 : upsilonUpperTerm 100000000 1188 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1189 : upsilonUpperTerm 100000000 1189 = 112500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1190 : upsilonUpperTerm 100000000 1190 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1191 : upsilonUpperTerm 100000000 1191 = 201010102 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1192 : upsilonUpperTerm 100000000 1192 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1193 : upsilonUpperTerm 100000000 1193 = 100167786 := by
      rw [upsilonUpperTerm_of_factors _ _ [1193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1194 : upsilonUpperTerm 100000000 1194 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1195 : upsilonUpperTerm 100000000 1195 = 151260505 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1196 : upsilonUpperTerm 100000000 1196 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1197 : upsilonUpperTerm 100000000 1197 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1198 : upsilonUpperTerm 100000000 1198 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1199 : upsilonUpperTerm 100000000 1199 = 122222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1200 : upsilonUpperTerm 100000000 1200 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1201 : upsilonUpperTerm 100000000 1201 = 100166667 := by
      rw [upsilonUpperTerm_of_factors _ _ [1201] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1202 : upsilonUpperTerm 100000000 1202 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1203 : upsilonUpperTerm 100000000 1203 = 201000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1204 : upsilonUpperTerm 100000000 1204 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1205 : upsilonUpperTerm 100000000 1205 = 151250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1206 : upsilonUpperTerm 100000000 1206 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1207 : upsilonUpperTerm 100000000 1207 = 115714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1208 : upsilonUpperTerm 100000000 1208 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1209 : upsilonUpperTerm 100000000 1209 = 248888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1210 : upsilonUpperTerm 100000000 1210 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1211 : upsilonUpperTerm 100000000 1211 = 134883721 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1212 : upsilonUpperTerm 100000000 1212 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1213 : upsilonUpperTerm 100000000 1213 = 100165017 := by
      rw [upsilonUpperTerm_of_factors _ _ [1213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1214 : upsilonUpperTerm 100000000 1214 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1215 : upsilonUpperTerm 100000000 1215 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1216 : upsilonUpperTerm 100000000 1216 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1184 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1184 1 = 307692308 := upsilonUpperBlock_step b0 h1185
    have b2 : upsilonUpperBlock 100000000 1184 2 = 307692308 := upsilonUpperBlock_step b1 h1186
    have b3 : upsilonUpperBlock 100000000 1184 3 = 407860943 := upsilonUpperBlock_step b2 h1187
    have b4 : upsilonUpperBlock 100000000 1184 4 = 407860943 := upsilonUpperBlock_step b3 h1188
    have b5 : upsilonUpperBlock 100000000 1184 5 = 520360944 := upsilonUpperBlock_step b4 h1189
    have b6 : upsilonUpperBlock 100000000 1184 6 = 520360944 := upsilonUpperBlock_step b5 h1190
    have b7 : upsilonUpperBlock 100000000 1184 7 = 721371046 := upsilonUpperBlock_step b6 h1191
    have b8 : upsilonUpperBlock 100000000 1184 8 = 721371046 := upsilonUpperBlock_step b7 h1192
    have b9 : upsilonUpperBlock 100000000 1184 9 = 821538832 := upsilonUpperBlock_step b8 h1193
    have b10 : upsilonUpperBlock 100000000 1184 10 = 821538832 := upsilonUpperBlock_step b9 h1194
    have b11 : upsilonUpperBlock 100000000 1184 11 = 972799337 := upsilonUpperBlock_step b10 h1195
    have b12 : upsilonUpperBlock 100000000 1184 12 = 972799337 := upsilonUpperBlock_step b11 h1196
    have b13 : upsilonUpperBlock 100000000 1184 13 = 972799337 := upsilonUpperBlock_step b12 h1197
    have b14 : upsilonUpperBlock 100000000 1184 14 = 972799337 := upsilonUpperBlock_step b13 h1198
    have b15 : upsilonUpperBlock 100000000 1184 15 = 1095021560 := upsilonUpperBlock_step b14 h1199
    have b16 : upsilonUpperBlock 100000000 1184 16 = 1095021560 := upsilonUpperBlock_step b15 h1200
    have b17 : upsilonUpperBlock 100000000 1184 17 = 1195188227 := upsilonUpperBlock_step b16 h1201
    have b18 : upsilonUpperBlock 100000000 1184 18 = 1195188227 := upsilonUpperBlock_step b17 h1202
    have b19 : upsilonUpperBlock 100000000 1184 19 = 1396188228 := upsilonUpperBlock_step b18 h1203
    have b20 : upsilonUpperBlock 100000000 1184 20 = 1396188228 := upsilonUpperBlock_step b19 h1204
    have b21 : upsilonUpperBlock 100000000 1184 21 = 1547438229 := upsilonUpperBlock_step b20 h1205
    have b22 : upsilonUpperBlock 100000000 1184 22 = 1547438229 := upsilonUpperBlock_step b21 h1206
    have b23 : upsilonUpperBlock 100000000 1184 23 = 1663152515 := upsilonUpperBlock_step b22 h1207
    have b24 : upsilonUpperBlock 100000000 1184 24 = 1663152515 := upsilonUpperBlock_step b23 h1208
    have b25 : upsilonUpperBlock 100000000 1184 25 = 1912041404 := upsilonUpperBlock_step b24 h1209
    have b26 : upsilonUpperBlock 100000000 1184 26 = 1912041404 := upsilonUpperBlock_step b25 h1210
    have b27 : upsilonUpperBlock 100000000 1184 27 = 2046925125 := upsilonUpperBlock_step b26 h1211
    have b28 : upsilonUpperBlock 100000000 1184 28 = 2046925125 := upsilonUpperBlock_step b27 h1212
    have b29 : upsilonUpperBlock 100000000 1184 29 = 2147090142 := upsilonUpperBlock_step b28 h1213
    have b30 : upsilonUpperBlock 100000000 1184 30 = 2147090142 := upsilonUpperBlock_step b29 h1214
    have b31 : upsilonUpperBlock 100000000 1184 31 = 2147090142 := upsilonUpperBlock_step b30 h1215
    have b32 : upsilonUpperBlock 100000000 1184 32 = 2147090142 := upsilonUpperBlock_step b31 h1216
    exact b32
  ·
    have h1217 : upsilonUpperTerm 100000000 1217 = 100164474 := by
      rw [upsilonUpperTerm_of_factors _ _ [1217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1218 : upsilonUpperTerm 100000000 1218 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1219 : upsilonUpperTerm 100000000 1219 = 113286714 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1220 : upsilonUpperTerm 100000000 1220 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1221 : upsilonUpperTerm 100000000 1221 = 253333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1222 : upsilonUpperTerm 100000000 1222 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1223 : upsilonUpperTerm 100000000 1223 = 100163667 := by
      rw [upsilonUpperTerm_of_factors _ _ [1223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1224 : upsilonUpperTerm 100000000 1224 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1225 : upsilonUpperTerm 100000000 1225 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1226 : upsilonUpperTerm 100000000 1226 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1227 : upsilonUpperTerm 100000000 1227 = 200980393 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1228 : upsilonUpperTerm 100000000 1228 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1229 : upsilonUpperTerm 100000000 1229 = 100162867 := by
      rw [upsilonUpperTerm_of_factors _ _ [1229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1230 : upsilonUpperTerm 100000000 1230 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1231 : upsilonUpperTerm 100000000 1231 = 100162602 := by
      rw [upsilonUpperTerm_of_factors _ _ [1231] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1232 : upsilonUpperTerm 100000000 1232 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1233 : upsilonUpperTerm 100000000 1233 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1234 : upsilonUpperTerm 100000000 1234 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1235 : upsilonUpperTerm 100000000 1235 = 194444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1236 : upsilonUpperTerm 100000000 1236 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1237 : upsilonUpperTerm 100000000 1237 = 100161813 := by
      rw [upsilonUpperTerm_of_factors _ _ [1237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1238 : upsilonUpperTerm 100000000 1238 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1239 : upsilonUpperTerm 100000000 1239 = 275862069 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1240 : upsilonUpperTerm 100000000 1240 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1241 : upsilonUpperTerm 100000000 1241 = 115625001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1242 : upsilonUpperTerm 100000000 1242 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1243 : upsilonUpperTerm 100000000 1243 = 122142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1244 : upsilonUpperTerm 100000000 1244 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1245 : upsilonUpperTerm 100000000 1245 = 307317074 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1246 : upsilonUpperTerm 100000000 1246 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1247 : upsilonUpperTerm 100000000 1247 = 112244898 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1248 : upsilonUpperTerm 100000000 1248 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1216 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1216 1 = 100164474 := upsilonUpperBlock_step b0 h1217
    have b2 : upsilonUpperBlock 100000000 1216 2 = 100164474 := upsilonUpperBlock_step b1 h1218
    have b3 : upsilonUpperBlock 100000000 1216 3 = 213451188 := upsilonUpperBlock_step b2 h1219
    have b4 : upsilonUpperBlock 100000000 1216 4 = 213451188 := upsilonUpperBlock_step b3 h1220
    have b5 : upsilonUpperBlock 100000000 1216 5 = 466784522 := upsilonUpperBlock_step b4 h1221
    have b6 : upsilonUpperBlock 100000000 1216 6 = 466784522 := upsilonUpperBlock_step b5 h1222
    have b7 : upsilonUpperBlock 100000000 1216 7 = 566948189 := upsilonUpperBlock_step b6 h1223
    have b8 : upsilonUpperBlock 100000000 1216 8 = 566948189 := upsilonUpperBlock_step b7 h1224
    have b9 : upsilonUpperBlock 100000000 1216 9 = 566948189 := upsilonUpperBlock_step b8 h1225
    have b10 : upsilonUpperBlock 100000000 1216 10 = 566948189 := upsilonUpperBlock_step b9 h1226
    have b11 : upsilonUpperBlock 100000000 1216 11 = 767928582 := upsilonUpperBlock_step b10 h1227
    have b12 : upsilonUpperBlock 100000000 1216 12 = 767928582 := upsilonUpperBlock_step b11 h1228
    have b13 : upsilonUpperBlock 100000000 1216 13 = 868091449 := upsilonUpperBlock_step b12 h1229
    have b14 : upsilonUpperBlock 100000000 1216 14 = 868091449 := upsilonUpperBlock_step b13 h1230
    have b15 : upsilonUpperBlock 100000000 1216 15 = 968254051 := upsilonUpperBlock_step b14 h1231
    have b16 : upsilonUpperBlock 100000000 1216 16 = 968254051 := upsilonUpperBlock_step b15 h1232
    have b17 : upsilonUpperBlock 100000000 1216 17 = 968254051 := upsilonUpperBlock_step b16 h1233
    have b18 : upsilonUpperBlock 100000000 1216 18 = 968254051 := upsilonUpperBlock_step b17 h1234
    have b19 : upsilonUpperBlock 100000000 1216 19 = 1162698496 := upsilonUpperBlock_step b18 h1235
    have b20 : upsilonUpperBlock 100000000 1216 20 = 1162698496 := upsilonUpperBlock_step b19 h1236
    have b21 : upsilonUpperBlock 100000000 1216 21 = 1262860309 := upsilonUpperBlock_step b20 h1237
    have b22 : upsilonUpperBlock 100000000 1216 22 = 1262860309 := upsilonUpperBlock_step b21 h1238
    have b23 : upsilonUpperBlock 100000000 1216 23 = 1538722378 := upsilonUpperBlock_step b22 h1239
    have b24 : upsilonUpperBlock 100000000 1216 24 = 1538722378 := upsilonUpperBlock_step b23 h1240
    have b25 : upsilonUpperBlock 100000000 1216 25 = 1654347379 := upsilonUpperBlock_step b24 h1241
    have b26 : upsilonUpperBlock 100000000 1216 26 = 1654347379 := upsilonUpperBlock_step b25 h1242
    have b27 : upsilonUpperBlock 100000000 1216 27 = 1776490237 := upsilonUpperBlock_step b26 h1243
    have b28 : upsilonUpperBlock 100000000 1216 28 = 1776490237 := upsilonUpperBlock_step b27 h1244
    have b29 : upsilonUpperBlock 100000000 1216 29 = 2083807311 := upsilonUpperBlock_step b28 h1245
    have b30 : upsilonUpperBlock 100000000 1216 30 = 2083807311 := upsilonUpperBlock_step b29 h1246
    have b31 : upsilonUpperBlock 100000000 1216 31 = 2196052209 := upsilonUpperBlock_step b30 h1247
    have b32 : upsilonUpperBlock 100000000 1216 32 = 2196052209 := upsilonUpperBlock_step b31 h1248
    exact b32
  ·
    have h1249 : upsilonUpperTerm 100000000 1249 = 100160257 := by
      rw [upsilonUpperTerm_of_factors _ _ [1249] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1250 : upsilonUpperTerm 100000000 1250 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1251 : upsilonUpperTerm 100000000 1251 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1252 : upsilonUpperTerm 100000000 1252 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1253 : upsilonUpperTerm 100000000 1253 = 134831461 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1254 : upsilonUpperTerm 100000000 1254 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1255 : upsilonUpperTerm 100000000 1255 = 151200001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1256 : upsilonUpperTerm 100000000 1256 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1257 : upsilonUpperTerm 100000000 1257 = 200956938 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1258 : upsilonUpperTerm 100000000 1258 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1259 : upsilonUpperTerm 100000000 1259 = 100158983 := by
      rw [upsilonUpperTerm_of_factors _ _ [1259] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1260 : upsilonUpperTerm 100000000 1260 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1261 : upsilonUpperTerm 100000000 1261 = 119097223 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1262 : upsilonUpperTerm 100000000 1262 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1263 : upsilonUpperTerm 100000000 1263 = 200952381 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1264 : upsilonUpperTerm 100000000 1264 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1265 : upsilonUpperTerm 100000000 1265 = 196363637 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1266 : upsilonUpperTerm 100000000 1266 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1267 : upsilonUpperTerm 100000000 1267 = 134814815 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1268 : upsilonUpperTerm 100000000 1268 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1269 : upsilonUpperTerm 100000000 1269 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1270 : upsilonUpperTerm 100000000 1270 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1271 : upsilonUpperTerm 100000000 1271 = 112000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1272 : upsilonUpperTerm 100000000 1272 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1273 : upsilonUpperTerm 100000000 1273 = 114478115 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1274 : upsilonUpperTerm 100000000 1274 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1275 : upsilonUpperTerm 100000000 1275 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1276 : upsilonUpperTerm 100000000 1276 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1277 : upsilonUpperTerm 100000000 1277 = 100156740 := by
      rw [upsilonUpperTerm_of_factors _ _ [1277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1278 : upsilonUpperTerm 100000000 1278 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1279 : upsilonUpperTerm 100000000 1279 = 100156495 := by
      rw [upsilonUpperTerm_of_factors _ _ [1279] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1280 : upsilonUpperTerm 100000000 1280 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1248 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1248 1 = 100160257 := upsilonUpperBlock_step b0 h1249
    have b2 : upsilonUpperBlock 100000000 1248 2 = 100160257 := upsilonUpperBlock_step b1 h1250
    have b3 : upsilonUpperBlock 100000000 1248 3 = 100160257 := upsilonUpperBlock_step b2 h1251
    have b4 : upsilonUpperBlock 100000000 1248 4 = 100160257 := upsilonUpperBlock_step b3 h1252
    have b5 : upsilonUpperBlock 100000000 1248 5 = 234991718 := upsilonUpperBlock_step b4 h1253
    have b6 : upsilonUpperBlock 100000000 1248 6 = 234991718 := upsilonUpperBlock_step b5 h1254
    have b7 : upsilonUpperBlock 100000000 1248 7 = 386191719 := upsilonUpperBlock_step b6 h1255
    have b8 : upsilonUpperBlock 100000000 1248 8 = 386191719 := upsilonUpperBlock_step b7 h1256
    have b9 : upsilonUpperBlock 100000000 1248 9 = 587148657 := upsilonUpperBlock_step b8 h1257
    have b10 : upsilonUpperBlock 100000000 1248 10 = 587148657 := upsilonUpperBlock_step b9 h1258
    have b11 : upsilonUpperBlock 100000000 1248 11 = 687307640 := upsilonUpperBlock_step b10 h1259
    have b12 : upsilonUpperBlock 100000000 1248 12 = 687307640 := upsilonUpperBlock_step b11 h1260
    have b13 : upsilonUpperBlock 100000000 1248 13 = 806404863 := upsilonUpperBlock_step b12 h1261
    have b14 : upsilonUpperBlock 100000000 1248 14 = 806404863 := upsilonUpperBlock_step b13 h1262
    have b15 : upsilonUpperBlock 100000000 1248 15 = 1007357244 := upsilonUpperBlock_step b14 h1263
    have b16 : upsilonUpperBlock 100000000 1248 16 = 1007357244 := upsilonUpperBlock_step b15 h1264
    have b17 : upsilonUpperBlock 100000000 1248 17 = 1203720881 := upsilonUpperBlock_step b16 h1265
    have b18 : upsilonUpperBlock 100000000 1248 18 = 1203720881 := upsilonUpperBlock_step b17 h1266
    have b19 : upsilonUpperBlock 100000000 1248 19 = 1338535696 := upsilonUpperBlock_step b18 h1267
    have b20 : upsilonUpperBlock 100000000 1248 20 = 1338535696 := upsilonUpperBlock_step b19 h1268
    have b21 : upsilonUpperBlock 100000000 1248 21 = 1338535696 := upsilonUpperBlock_step b20 h1269
    have b22 : upsilonUpperBlock 100000000 1248 22 = 1338535696 := upsilonUpperBlock_step b21 h1270
    have b23 : upsilonUpperBlock 100000000 1248 23 = 1450535697 := upsilonUpperBlock_step b22 h1271
    have b24 : upsilonUpperBlock 100000000 1248 24 = 1450535697 := upsilonUpperBlock_step b23 h1272
    have b25 : upsilonUpperBlock 100000000 1248 25 = 1565013812 := upsilonUpperBlock_step b24 h1273
    have b26 : upsilonUpperBlock 100000000 1248 26 = 1565013812 := upsilonUpperBlock_step b25 h1274
    have b27 : upsilonUpperBlock 100000000 1248 27 = 1565013812 := upsilonUpperBlock_step b26 h1275
    have b28 : upsilonUpperBlock 100000000 1248 28 = 1565013812 := upsilonUpperBlock_step b27 h1276
    have b29 : upsilonUpperBlock 100000000 1248 29 = 1665170552 := upsilonUpperBlock_step b28 h1277
    have b30 : upsilonUpperBlock 100000000 1248 30 = 1665170552 := upsilonUpperBlock_step b29 h1278
    have b31 : upsilonUpperBlock 100000000 1248 31 = 1765327047 := upsilonUpperBlock_step b30 h1279
    have b32 : upsilonUpperBlock 100000000 1248 32 = 1765327047 := upsilonUpperBlock_step b31 h1280
    exact b32
  ·
    have h1281 : upsilonUpperTerm 100000000 1281 = 275555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1282 : upsilonUpperTerm 100000000 1282 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1283 : upsilonUpperTerm 100000000 1283 = 100156007 := by
      rw [upsilonUpperTerm_of_factors _ _ [1283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1284 : upsilonUpperTerm 100000000 1284 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1285 : upsilonUpperTerm 100000000 1285 = 151171876 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1286 : upsilonUpperTerm 100000000 1286 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1287 : upsilonUpperTerm 100000000 1287 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1288 : upsilonUpperTerm 100000000 1288 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1289 : upsilonUpperTerm 100000000 1289 = 100155280 := by
      rw [upsilonUpperTerm_of_factors _ _ [1289] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1290 : upsilonUpperTerm 100000000 1290 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1291 : upsilonUpperTerm 100000000 1291 = 100155039 := by
      rw [upsilonUpperTerm_of_factors _ _ [1291] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1292 : upsilonUpperTerm 100000000 1292 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1293 : upsilonUpperTerm 100000000 1293 = 200930233 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1294 : upsilonUpperTerm 100000000 1294 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1295 : upsilonUpperTerm 100000000 1295 = 211111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1296 : upsilonUpperTerm 100000000 1296 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1297 : upsilonUpperTerm 100000000 1297 = 100154321 := by
      rw [upsilonUpperTerm_of_factors _ _ [1297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1298 : upsilonUpperTerm 100000000 1298 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1280 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1280 1 = 275555556 := upsilonUpperBlock_step b0 h1281
    have b2 : upsilonUpperBlock 100000000 1280 2 = 275555556 := upsilonUpperBlock_step b1 h1282
    have b3 : upsilonUpperBlock 100000000 1280 3 = 375711563 := upsilonUpperBlock_step b2 h1283
    have b4 : upsilonUpperBlock 100000000 1280 4 = 375711563 := upsilonUpperBlock_step b3 h1284
    have b5 : upsilonUpperBlock 100000000 1280 5 = 526883439 := upsilonUpperBlock_step b4 h1285
    have b6 : upsilonUpperBlock 100000000 1280 6 = 526883439 := upsilonUpperBlock_step b5 h1286
    have b7 : upsilonUpperBlock 100000000 1280 7 = 526883439 := upsilonUpperBlock_step b6 h1287
    have b8 : upsilonUpperBlock 100000000 1280 8 = 526883439 := upsilonUpperBlock_step b7 h1288
    have b9 : upsilonUpperBlock 100000000 1280 9 = 627038719 := upsilonUpperBlock_step b8 h1289
    have b10 : upsilonUpperBlock 100000000 1280 10 = 627038719 := upsilonUpperBlock_step b9 h1290
    have b11 : upsilonUpperBlock 100000000 1280 11 = 727193758 := upsilonUpperBlock_step b10 h1291
    have b12 : upsilonUpperBlock 100000000 1280 12 = 727193758 := upsilonUpperBlock_step b11 h1292
    have b13 : upsilonUpperBlock 100000000 1280 13 = 928123991 := upsilonUpperBlock_step b12 h1293
    have b14 : upsilonUpperBlock 100000000 1280 14 = 928123991 := upsilonUpperBlock_step b13 h1294
    have b15 : upsilonUpperBlock 100000000 1280 15 = 1139235103 := upsilonUpperBlock_step b14 h1295
    have b16 : upsilonUpperBlock 100000000 1280 16 = 1139235103 := upsilonUpperBlock_step b15 h1296
    have b17 : upsilonUpperBlock 100000000 1280 17 = 1239389424 := upsilonUpperBlock_step b16 h1297
    have b18 : upsilonUpperBlock 100000000 1280 18 = 1239389424 := upsilonUpperBlock_step b17 h1298
    exact b18
  ·
    have h1299 : upsilonUpperTerm 100000000 1299 = 200925926 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1300 : upsilonUpperTerm 100000000 1300 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1301 : upsilonUpperTerm 100000000 1301 = 100153847 := by
      rw [upsilonUpperTerm_of_factors _ _ [1301] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1302 : upsilonUpperTerm 100000000 1302 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1303 : upsilonUpperTerm 100000000 1303 = 100153610 := by
      rw [upsilonUpperTerm_of_factors _ _ [1303] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1304 : upsilonUpperTerm 100000000 1304 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1305 : upsilonUpperTerm 100000000 1305 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1306 : upsilonUpperTerm 100000000 1306 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1307 : upsilonUpperTerm 100000000 1307 = 100153140 := by
      rw [upsilonUpperTerm_of_factors _ _ [1307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1308 : upsilonUpperTerm 100000000 1308 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1309 : upsilonUpperTerm 100000000 1309 = 180000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1310 : upsilonUpperTerm 100000000 1310 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1311 : upsilonUpperTerm 100000000 1311 = 242424243 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1312 : upsilonUpperTerm 100000000 1312 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1298 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1298 1 = 200925926 := upsilonUpperBlock_step b0 h1299
    have b2 : upsilonUpperBlock 100000000 1298 2 = 200925926 := upsilonUpperBlock_step b1 h1300
    have b3 : upsilonUpperBlock 100000000 1298 3 = 301079773 := upsilonUpperBlock_step b2 h1301
    have b4 : upsilonUpperBlock 100000000 1298 4 = 301079773 := upsilonUpperBlock_step b3 h1302
    have b5 : upsilonUpperBlock 100000000 1298 5 = 401233383 := upsilonUpperBlock_step b4 h1303
    have b6 : upsilonUpperBlock 100000000 1298 6 = 401233383 := upsilonUpperBlock_step b5 h1304
    have b7 : upsilonUpperBlock 100000000 1298 7 = 401233383 := upsilonUpperBlock_step b6 h1305
    have b8 : upsilonUpperBlock 100000000 1298 8 = 401233383 := upsilonUpperBlock_step b7 h1306
    have b9 : upsilonUpperBlock 100000000 1298 9 = 501386523 := upsilonUpperBlock_step b8 h1307
    have b10 : upsilonUpperBlock 100000000 1298 10 = 501386523 := upsilonUpperBlock_step b9 h1308
    have b11 : upsilonUpperBlock 100000000 1298 11 = 681386524 := upsilonUpperBlock_step b10 h1309
    have b12 : upsilonUpperBlock 100000000 1298 12 = 681386524 := upsilonUpperBlock_step b11 h1310
    have b13 : upsilonUpperBlock 100000000 1298 13 = 923810767 := upsilonUpperBlock_step b12 h1311
    have b14 : upsilonUpperBlock 100000000 1298 14 = 923810767 := upsilonUpperBlock_step b13 h1312
    exact b14
  ·
    have h1313 : upsilonUpperTerm 100000000 1313 = 119000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1314 : upsilonUpperTerm 100000000 1314 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1315 : upsilonUpperTerm 100000000 1315 = 151145039 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1316 : upsilonUpperTerm 100000000 1316 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1317 : upsilonUpperTerm 100000000 1317 = 200913243 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1318 : upsilonUpperTerm 100000000 1318 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1319 : upsilonUpperTerm 100000000 1319 = 100151746 := by
      rw [upsilonUpperTerm_of_factors _ _ [1319] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1320 : upsilonUpperTerm 100000000 1320 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1321 : upsilonUpperTerm 100000000 1321 = 100151516 := by
      rw [upsilonUpperTerm_of_factors _ _ [1321] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1322 : upsilonUpperTerm 100000000 1322 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1323 : upsilonUpperTerm 100000000 1323 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1324 : upsilonUpperTerm 100000000 1324 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1325 : upsilonUpperTerm 100000000 1325 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1326 : upsilonUpperTerm 100000000 1326 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1327 : upsilonUpperTerm 100000000 1327 = 100150830 := by
      rw [upsilonUpperTerm_of_factors _ _ [1327] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1328 : upsilonUpperTerm 100000000 1328 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1329 : upsilonUpperTerm 100000000 1329 = 200904978 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1330 : upsilonUpperTerm 100000000 1330 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1331 : upsilonUpperTerm 100000000 1331 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1332 : upsilonUpperTerm 100000000 1332 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1333 : upsilonUpperTerm 100000000 1333 = 111746032 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1334 : upsilonUpperTerm 100000000 1334 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1335 : upsilonUpperTerm 100000000 1335 = 306818182 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1336 : upsilonUpperTerm 100000000 1336 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1337 : upsilonUpperTerm 100000000 1337 = 134736843 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1338 : upsilonUpperTerm 100000000 1338 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1339 : upsilonUpperTerm 100000000 1339 = 118954249 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1340 : upsilonUpperTerm 100000000 1340 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1341 : upsilonUpperTerm 100000000 1341 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1342 : upsilonUpperTerm 100000000 1342 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1343 : upsilonUpperTerm 100000000 1343 = 115384616 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1344 : upsilonUpperTerm 100000000 1344 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1312 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1312 1 = 119000001 := upsilonUpperBlock_step b0 h1313
    have b2 : upsilonUpperBlock 100000000 1312 2 = 119000001 := upsilonUpperBlock_step b1 h1314
    have b3 : upsilonUpperBlock 100000000 1312 3 = 270145040 := upsilonUpperBlock_step b2 h1315
    have b4 : upsilonUpperBlock 100000000 1312 4 = 270145040 := upsilonUpperBlock_step b3 h1316
    have b5 : upsilonUpperBlock 100000000 1312 5 = 471058283 := upsilonUpperBlock_step b4 h1317
    have b6 : upsilonUpperBlock 100000000 1312 6 = 471058283 := upsilonUpperBlock_step b5 h1318
    have b7 : upsilonUpperBlock 100000000 1312 7 = 571210029 := upsilonUpperBlock_step b6 h1319
    have b8 : upsilonUpperBlock 100000000 1312 8 = 571210029 := upsilonUpperBlock_step b7 h1320
    have b9 : upsilonUpperBlock 100000000 1312 9 = 671361545 := upsilonUpperBlock_step b8 h1321
    have b10 : upsilonUpperBlock 100000000 1312 10 = 671361545 := upsilonUpperBlock_step b9 h1322
    have b11 : upsilonUpperBlock 100000000 1312 11 = 671361545 := upsilonUpperBlock_step b10 h1323
    have b12 : upsilonUpperBlock 100000000 1312 12 = 671361545 := upsilonUpperBlock_step b11 h1324
    have b13 : upsilonUpperBlock 100000000 1312 13 = 671361545 := upsilonUpperBlock_step b12 h1325
    have b14 : upsilonUpperBlock 100000000 1312 14 = 671361545 := upsilonUpperBlock_step b13 h1326
    have b15 : upsilonUpperBlock 100000000 1312 15 = 771512375 := upsilonUpperBlock_step b14 h1327
    have b16 : upsilonUpperBlock 100000000 1312 16 = 771512375 := upsilonUpperBlock_step b15 h1328
    have b17 : upsilonUpperBlock 100000000 1312 17 = 972417353 := upsilonUpperBlock_step b16 h1329
    have b18 : upsilonUpperBlock 100000000 1312 18 = 972417353 := upsilonUpperBlock_step b17 h1330
    have b19 : upsilonUpperBlock 100000000 1312 19 = 972417353 := upsilonUpperBlock_step b18 h1331
    have b20 : upsilonUpperBlock 100000000 1312 20 = 972417353 := upsilonUpperBlock_step b19 h1332
    have b21 : upsilonUpperBlock 100000000 1312 21 = 1084163385 := upsilonUpperBlock_step b20 h1333
    have b22 : upsilonUpperBlock 100000000 1312 22 = 1084163385 := upsilonUpperBlock_step b21 h1334
    have b23 : upsilonUpperBlock 100000000 1312 23 = 1390981567 := upsilonUpperBlock_step b22 h1335
    have b24 : upsilonUpperBlock 100000000 1312 24 = 1390981567 := upsilonUpperBlock_step b23 h1336
    have b25 : upsilonUpperBlock 100000000 1312 25 = 1525718410 := upsilonUpperBlock_step b24 h1337
    have b26 : upsilonUpperBlock 100000000 1312 26 = 1525718410 := upsilonUpperBlock_step b25 h1338
    have b27 : upsilonUpperBlock 100000000 1312 27 = 1644672659 := upsilonUpperBlock_step b26 h1339
    have b28 : upsilonUpperBlock 100000000 1312 28 = 1644672659 := upsilonUpperBlock_step b27 h1340
    have b29 : upsilonUpperBlock 100000000 1312 29 = 1644672659 := upsilonUpperBlock_step b28 h1341
    have b30 : upsilonUpperBlock 100000000 1312 30 = 1644672659 := upsilonUpperBlock_step b29 h1342
    have b31 : upsilonUpperBlock 100000000 1312 31 = 1760057275 := upsilonUpperBlock_step b30 h1343
    have b32 : upsilonUpperBlock 100000000 1312 32 = 1760057275 := upsilonUpperBlock_step b31 h1344
    exact b32

end Subcubic.UpsilonFinite
