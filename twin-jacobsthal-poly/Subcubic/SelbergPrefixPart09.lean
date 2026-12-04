import Subcubic.SelbergPrefixPart07

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_09 :
    selbergScaledBlock 100000000 1152 32 = 1312107 ∧
    selbergScaledBlock 100000000 1184 25 = 1282318 ∧
    selbergScaledBlock 100000000 1209 7 = 179407 ∧
    selbergScaledBlock 100000000 1216 32 = 1429538 ∧
    selbergScaledBlock 100000000 1248 32 = 1209072 ∧
    selbergScaledBlock 100000000 1280 32 = 1355348 ∧
    selbergScaledBlock 100000000 1312 32 = 1104028 ∧
    selbergScaledBlock 100000000 1344 32 = 1247541 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1153 : selbergScaledTerm 100000000 1153 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [1153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1154 : selbergScaledTerm 100000000 1154 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1155 : selbergScaledTerm 100000000 1155 = 208333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1156 : selbergScaledTerm 100000000 1156 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1157 : selbergScaledTerm 100000000 1157 = 94696 := by
      rw [selbergScaledTerm_of_factors _ _ [13,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1158 : selbergScaledTerm 100000000 1158 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1159 : selbergScaledTerm 100000000 1159 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [19,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1160 : selbergScaledTerm 100000000 1160 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1161 : selbergScaledTerm 100000000 1161 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1162 : selbergScaledTerm 100000000 1162 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1163 : selbergScaledTerm 100000000 1163 = 86058 := by
      rw [selbergScaledTerm_of_factors _ _ [1163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1164 : selbergScaledTerm 100000000 1164 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1165 : selbergScaledTerm 100000000 1165 = 107758 := by
      rw [selbergScaledTerm_of_factors _ _ [5,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1166 : selbergScaledTerm 100000000 1166 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1167 : selbergScaledTerm 100000000 1167 = 128865 := by
      rw [selbergScaledTerm_of_factors _ _ [3,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1168 : selbergScaledTerm 100000000 1168 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1169 : selbergScaledTerm 100000000 1169 = 100401 := by
      rw [selbergScaledTerm_of_factors _ _ [7,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1170 : selbergScaledTerm 100000000 1170 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1171 : selbergScaledTerm 100000000 1171 = 85470 := by
      rw [selbergScaledTerm_of_factors _ _ [1171] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1172 : selbergScaledTerm 100000000 1172 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1173 : selbergScaledTerm 100000000 1173 = 142045 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1174 : selbergScaledTerm 100000000 1174 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1175 : selbergScaledTerm 100000000 1175 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1176 : selbergScaledTerm 100000000 1176 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1177 : selbergScaledTerm 100000000 1177 = 94339 := by
      rw [selbergScaledTerm_of_factors _ _ [11,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1178 : selbergScaledTerm 100000000 1178 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1179 : selbergScaledTerm 100000000 1179 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1180 : selbergScaledTerm 100000000 1180 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1181 : selbergScaledTerm 100000000 1181 = 84745 := by
      rw [selbergScaledTerm_of_factors _ _ [1181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1182 : selbergScaledTerm 100000000 1182 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1183 : selbergScaledTerm 100000000 1183 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1184 : selbergScaledTerm 100000000 1184 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1152 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1152 1 = 86805 := selbergScaledBlock_step b0 h1153
    have b2 : selbergScaledBlock 100000000 1152 2 = 86805 := selbergScaledBlock_step b1 h1154
    have b3 : selbergScaledBlock 100000000 1152 3 = 295138 := selbergScaledBlock_step b2 h1155
    have b4 : selbergScaledBlock 100000000 1152 4 = 295138 := selbergScaledBlock_step b3 h1156
    have b5 : selbergScaledBlock 100000000 1152 5 = 389834 := selbergScaledBlock_step b4 h1157
    have b6 : selbergScaledBlock 100000000 1152 6 = 389834 := selbergScaledBlock_step b5 h1158
    have b7 : selbergScaledBlock 100000000 1152 7 = 482426 := selbergScaledBlock_step b6 h1159
    have b8 : selbergScaledBlock 100000000 1152 8 = 482426 := selbergScaledBlock_step b7 h1160
    have b9 : selbergScaledBlock 100000000 1152 9 = 482426 := selbergScaledBlock_step b8 h1161
    have b10 : selbergScaledBlock 100000000 1152 10 = 482426 := selbergScaledBlock_step b9 h1162
    have b11 : selbergScaledBlock 100000000 1152 11 = 568484 := selbergScaledBlock_step b10 h1163
    have b12 : selbergScaledBlock 100000000 1152 12 = 568484 := selbergScaledBlock_step b11 h1164
    have b13 : selbergScaledBlock 100000000 1152 13 = 676242 := selbergScaledBlock_step b12 h1165
    have b14 : selbergScaledBlock 100000000 1152 14 = 676242 := selbergScaledBlock_step b13 h1166
    have b15 : selbergScaledBlock 100000000 1152 15 = 805107 := selbergScaledBlock_step b14 h1167
    have b16 : selbergScaledBlock 100000000 1152 16 = 805107 := selbergScaledBlock_step b15 h1168
    have b17 : selbergScaledBlock 100000000 1152 17 = 905508 := selbergScaledBlock_step b16 h1169
    have b18 : selbergScaledBlock 100000000 1152 18 = 905508 := selbergScaledBlock_step b17 h1170
    have b19 : selbergScaledBlock 100000000 1152 19 = 990978 := selbergScaledBlock_step b18 h1171
    have b20 : selbergScaledBlock 100000000 1152 20 = 990978 := selbergScaledBlock_step b19 h1172
    have b21 : selbergScaledBlock 100000000 1152 21 = 1133023 := selbergScaledBlock_step b20 h1173
    have b22 : selbergScaledBlock 100000000 1152 22 = 1133023 := selbergScaledBlock_step b21 h1174
    have b23 : selbergScaledBlock 100000000 1152 23 = 1133023 := selbergScaledBlock_step b22 h1175
    have b24 : selbergScaledBlock 100000000 1152 24 = 1133023 := selbergScaledBlock_step b23 h1176
    have b25 : selbergScaledBlock 100000000 1152 25 = 1227362 := selbergScaledBlock_step b24 h1177
    have b26 : selbergScaledBlock 100000000 1152 26 = 1227362 := selbergScaledBlock_step b25 h1178
    have b27 : selbergScaledBlock 100000000 1152 27 = 1227362 := selbergScaledBlock_step b26 h1179
    have b28 : selbergScaledBlock 100000000 1152 28 = 1227362 := selbergScaledBlock_step b27 h1180
    have b29 : selbergScaledBlock 100000000 1152 29 = 1312107 := selbergScaledBlock_step b28 h1181
    have b30 : selbergScaledBlock 100000000 1152 30 = 1312107 := selbergScaledBlock_step b29 h1182
    have b31 : selbergScaledBlock 100000000 1152 31 = 1312107 := selbergScaledBlock_step b30 h1183
    have b32 : selbergScaledBlock 100000000 1152 32 = 1312107 := selbergScaledBlock_step b31 h1184
    exact b32
  ·
    have h1185 : selbergScaledTerm 100000000 1185 = 160256 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1186 : selbergScaledTerm 100000000 1186 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1187 : selbergScaledTerm 100000000 1187 = 84317 := by
      rw [selbergScaledTerm_of_factors _ _ [1187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1188 : selbergScaledTerm 100000000 1188 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1189 : selbergScaledTerm 100000000 1189 = 89285 := by
      rw [selbergScaledTerm_of_factors _ _ [29,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1190 : selbergScaledTerm 100000000 1190 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1191 : selbergScaledTerm 100000000 1191 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [3,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1192 : selbergScaledTerm 100000000 1192 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1193 : selbergScaledTerm 100000000 1193 = 83892 := by
      rw [selbergScaledTerm_of_factors _ _ [1193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1194 : selbergScaledTerm 100000000 1194 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1195 : selbergScaledTerm 100000000 1195 = 105042 := by
      rw [selbergScaledTerm_of_factors _ _ [5,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1196 : selbergScaledTerm 100000000 1196 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1197 : selbergScaledTerm 100000000 1197 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1198 : selbergScaledTerm 100000000 1198 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1199 : selbergScaledTerm 100000000 1199 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [11,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1200 : selbergScaledTerm 100000000 1200 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1201 : selbergScaledTerm 100000000 1201 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [1201] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1202 : selbergScaledTerm 100000000 1202 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1203 : selbergScaledTerm 100000000 1203 = 125000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1204 : selbergScaledTerm 100000000 1204 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1205 : selbergScaledTerm 100000000 1205 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [5,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1206 : selbergScaledTerm 100000000 1206 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1207 : selbergScaledTerm 100000000 1207 = 89285 := by
      rw [selbergScaledTerm_of_factors _ _ [17,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1208 : selbergScaledTerm 100000000 1208 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1209 : selbergScaledTerm 100000000 1209 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 1184 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1184 1 = 160256 := selbergScaledBlock_step b0 h1185
    have b2 : selbergScaledBlock 100000000 1184 2 = 160256 := selbergScaledBlock_step b1 h1186
    have b3 : selbergScaledBlock 100000000 1184 3 = 244573 := selbergScaledBlock_step b2 h1187
    have b4 : selbergScaledBlock 100000000 1184 4 = 244573 := selbergScaledBlock_step b3 h1188
    have b5 : selbergScaledBlock 100000000 1184 5 = 333858 := selbergScaledBlock_step b4 h1189
    have b6 : selbergScaledBlock 100000000 1184 6 = 333858 := selbergScaledBlock_step b5 h1190
    have b7 : selbergScaledBlock 100000000 1184 7 = 460120 := selbergScaledBlock_step b6 h1191
    have b8 : selbergScaledBlock 100000000 1184 8 = 460120 := selbergScaledBlock_step b7 h1192
    have b9 : selbergScaledBlock 100000000 1184 9 = 544012 := selbergScaledBlock_step b8 h1193
    have b10 : selbergScaledBlock 100000000 1184 10 = 544012 := selbergScaledBlock_step b9 h1194
    have b11 : selbergScaledBlock 100000000 1184 11 = 649054 := selbergScaledBlock_step b10 h1195
    have b12 : selbergScaledBlock 100000000 1184 12 = 649054 := selbergScaledBlock_step b11 h1196
    have b13 : selbergScaledBlock 100000000 1184 13 = 649054 := selbergScaledBlock_step b12 h1197
    have b14 : selbergScaledBlock 100000000 1184 14 = 649054 := selbergScaledBlock_step b13 h1198
    have b15 : selbergScaledBlock 100000000 1184 15 = 741646 := selbergScaledBlock_step b14 h1199
    have b16 : selbergScaledBlock 100000000 1184 16 = 741646 := selbergScaledBlock_step b15 h1200
    have b17 : selbergScaledBlock 100000000 1184 17 = 824979 := selbergScaledBlock_step b16 h1201
    have b18 : selbergScaledBlock 100000000 1184 18 = 824979 := selbergScaledBlock_step b17 h1202
    have b19 : selbergScaledBlock 100000000 1184 19 = 949979 := selbergScaledBlock_step b18 h1203
    have b20 : selbergScaledBlock 100000000 1184 20 = 949979 := selbergScaledBlock_step b19 h1204
    have b21 : selbergScaledBlock 100000000 1184 21 = 1054145 := selbergScaledBlock_step b20 h1205
    have b22 : selbergScaledBlock 100000000 1184 22 = 1054145 := selbergScaledBlock_step b21 h1206
    have b23 : selbergScaledBlock 100000000 1184 23 = 1143430 := selbergScaledBlock_step b22 h1207
    have b24 : selbergScaledBlock 100000000 1184 24 = 1143430 := selbergScaledBlock_step b23 h1208
    have b25 : selbergScaledBlock 100000000 1184 25 = 1282318 := selbergScaledBlock_step b24 h1209
    exact b25
  ·
    have h1210 : selbergScaledTerm 100000000 1210 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1211 : selbergScaledTerm 100000000 1211 = 96899 := by
      rw [selbergScaledTerm_of_factors _ _ [7,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1212 : selbergScaledTerm 100000000 1212 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1213 : selbergScaledTerm 100000000 1213 = 82508 := by
      rw [selbergScaledTerm_of_factors _ _ [1213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1214 : selbergScaledTerm 100000000 1214 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1215 : selbergScaledTerm 100000000 1215 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1216 : selbergScaledTerm 100000000 1216 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1209 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1209 1 = 0 := selbergScaledBlock_step b0 h1210
    have b2 : selbergScaledBlock 100000000 1209 2 = 96899 := selbergScaledBlock_step b1 h1211
    have b3 : selbergScaledBlock 100000000 1209 3 = 96899 := selbergScaledBlock_step b2 h1212
    have b4 : selbergScaledBlock 100000000 1209 4 = 179407 := selbergScaledBlock_step b3 h1213
    have b5 : selbergScaledBlock 100000000 1209 5 = 179407 := selbergScaledBlock_step b4 h1214
    have b6 : selbergScaledBlock 100000000 1209 6 = 179407 := selbergScaledBlock_step b5 h1215
    have b7 : selbergScaledBlock 100000000 1209 7 = 179407 := selbergScaledBlock_step b6 h1216
    exact b7
  ·
    have h1217 : selbergScaledTerm 100000000 1217 = 82236 := by
      rw [selbergScaledTerm_of_factors _ _ [1217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1218 : selbergScaledTerm 100000000 1218 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1219 : selbergScaledTerm 100000000 1219 = 87412 := by
      rw [selbergScaledTerm_of_factors _ _ [23,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1220 : selbergScaledTerm 100000000 1220 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1221 : selbergScaledTerm 100000000 1221 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1222 : selbergScaledTerm 100000000 1222 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1223 : selbergScaledTerm 100000000 1223 = 81833 := by
      rw [selbergScaledTerm_of_factors _ _ [1223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1224 : selbergScaledTerm 100000000 1224 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1225 : selbergScaledTerm 100000000 1225 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1226 : selbergScaledTerm 100000000 1226 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1227 : selbergScaledTerm 100000000 1227 = 122549 := by
      rw [selbergScaledTerm_of_factors _ _ [3,409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1228 : selbergScaledTerm 100000000 1228 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1229 : selbergScaledTerm 100000000 1229 = 81433 := by
      rw [selbergScaledTerm_of_factors _ _ [1229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1230 : selbergScaledTerm 100000000 1230 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1231 : selbergScaledTerm 100000000 1231 = 81300 := by
      rw [selbergScaledTerm_of_factors _ _ [1231] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1232 : selbergScaledTerm 100000000 1232 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1233 : selbergScaledTerm 100000000 1233 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1234 : selbergScaledTerm 100000000 1234 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1235 : selbergScaledTerm 100000000 1235 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1236 : selbergScaledTerm 100000000 1236 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1237 : selbergScaledTerm 100000000 1237 = 80906 := by
      rw [selbergScaledTerm_of_factors _ _ [1237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1238 : selbergScaledTerm 100000000 1238 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1239 : selbergScaledTerm 100000000 1239 = 143678 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1240 : selbergScaledTerm 100000000 1240 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1241 : selbergScaledTerm 100000000 1241 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [17,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1242 : selbergScaledTerm 100000000 1242 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1243 : selbergScaledTerm 100000000 1243 = 89285 := by
      rw [selbergScaledTerm_of_factors _ _ [11,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1244 : selbergScaledTerm 100000000 1244 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1245 : selbergScaledTerm 100000000 1245 = 152439 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1246 : selbergScaledTerm 100000000 1246 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1247 : selbergScaledTerm 100000000 1247 = 85034 := by
      rw [selbergScaledTerm_of_factors _ _ [29,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1248 : selbergScaledTerm 100000000 1248 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1216 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1216 1 = 82236 := selbergScaledBlock_step b0 h1217
    have b2 : selbergScaledBlock 100000000 1216 2 = 82236 := selbergScaledBlock_step b1 h1218
    have b3 : selbergScaledBlock 100000000 1216 3 = 169648 := selbergScaledBlock_step b2 h1219
    have b4 : selbergScaledBlock 100000000 1216 4 = 169648 := selbergScaledBlock_step b3 h1220
    have b5 : selbergScaledBlock 100000000 1216 5 = 308536 := selbergScaledBlock_step b4 h1221
    have b6 : selbergScaledBlock 100000000 1216 6 = 308536 := selbergScaledBlock_step b5 h1222
    have b7 : selbergScaledBlock 100000000 1216 7 = 390369 := selbergScaledBlock_step b6 h1223
    have b8 : selbergScaledBlock 100000000 1216 8 = 390369 := selbergScaledBlock_step b7 h1224
    have b9 : selbergScaledBlock 100000000 1216 9 = 390369 := selbergScaledBlock_step b8 h1225
    have b10 : selbergScaledBlock 100000000 1216 10 = 390369 := selbergScaledBlock_step b9 h1226
    have b11 : selbergScaledBlock 100000000 1216 11 = 512918 := selbergScaledBlock_step b10 h1227
    have b12 : selbergScaledBlock 100000000 1216 12 = 512918 := selbergScaledBlock_step b11 h1228
    have b13 : selbergScaledBlock 100000000 1216 13 = 594351 := selbergScaledBlock_step b12 h1229
    have b14 : selbergScaledBlock 100000000 1216 14 = 594351 := selbergScaledBlock_step b13 h1230
    have b15 : selbergScaledBlock 100000000 1216 15 = 675651 := selbergScaledBlock_step b14 h1231
    have b16 : selbergScaledBlock 100000000 1216 16 = 675651 := selbergScaledBlock_step b15 h1232
    have b17 : selbergScaledBlock 100000000 1216 17 = 675651 := selbergScaledBlock_step b16 h1233
    have b18 : selbergScaledBlock 100000000 1216 18 = 675651 := selbergScaledBlock_step b17 h1234
    have b19 : selbergScaledBlock 100000000 1216 19 = 791391 := selbergScaledBlock_step b18 h1235
    have b20 : selbergScaledBlock 100000000 1216 20 = 791391 := selbergScaledBlock_step b19 h1236
    have b21 : selbergScaledBlock 100000000 1216 21 = 872297 := selbergScaledBlock_step b20 h1237
    have b22 : selbergScaledBlock 100000000 1216 22 = 872297 := selbergScaledBlock_step b21 h1238
    have b23 : selbergScaledBlock 100000000 1216 23 = 1015975 := selbergScaledBlock_step b22 h1239
    have b24 : selbergScaledBlock 100000000 1216 24 = 1015975 := selbergScaledBlock_step b23 h1240
    have b25 : selbergScaledBlock 100000000 1216 25 = 1102780 := selbergScaledBlock_step b24 h1241
    have b26 : selbergScaledBlock 100000000 1216 26 = 1102780 := selbergScaledBlock_step b25 h1242
    have b27 : selbergScaledBlock 100000000 1216 27 = 1192065 := selbergScaledBlock_step b26 h1243
    have b28 : selbergScaledBlock 100000000 1216 28 = 1192065 := selbergScaledBlock_step b27 h1244
    have b29 : selbergScaledBlock 100000000 1216 29 = 1344504 := selbergScaledBlock_step b28 h1245
    have b30 : selbergScaledBlock 100000000 1216 30 = 1344504 := selbergScaledBlock_step b29 h1246
    have b31 : selbergScaledBlock 100000000 1216 31 = 1429538 := selbergScaledBlock_step b30 h1247
    have b32 : selbergScaledBlock 100000000 1216 32 = 1429538 := selbergScaledBlock_step b31 h1248
    exact b32
  ·
    have h1249 : selbergScaledTerm 100000000 1249 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [1249] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1250 : selbergScaledTerm 100000000 1250 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1251 : selbergScaledTerm 100000000 1251 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1252 : selbergScaledTerm 100000000 1252 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1253 : selbergScaledTerm 100000000 1253 = 93632 := by
      rw [selbergScaledTerm_of_factors _ _ [7,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1254 : selbergScaledTerm 100000000 1254 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1255 : selbergScaledTerm 100000000 1255 = 100000 := by
      rw [selbergScaledTerm_of_factors _ _ [5,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1256 : selbergScaledTerm 100000000 1256 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1257 : selbergScaledTerm 100000000 1257 = 119617 := by
      rw [selbergScaledTerm_of_factors _ _ [3,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1258 : selbergScaledTerm 100000000 1258 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1259 : selbergScaledTerm 100000000 1259 = 79491 := by
      rw [selbergScaledTerm_of_factors _ _ [1259] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1260 : selbergScaledTerm 100000000 1260 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1261 : selbergScaledTerm 100000000 1261 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [13,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1262 : selbergScaledTerm 100000000 1262 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1263 : selbergScaledTerm 100000000 1263 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [3,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1264 : selbergScaledTerm 100000000 1264 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1265 : selbergScaledTerm 100000000 1265 = 113636 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1266 : selbergScaledTerm 100000000 1266 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1267 : selbergScaledTerm 100000000 1267 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [7,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1268 : selbergScaledTerm 100000000 1268 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1269 : selbergScaledTerm 100000000 1269 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1270 : selbergScaledTerm 100000000 1270 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1271 : selbergScaledTerm 100000000 1271 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [31,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1272 : selbergScaledTerm 100000000 1272 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1273 : selbergScaledTerm 100000000 1273 = 84175 := by
      rw [selbergScaledTerm_of_factors _ _ [19,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1274 : selbergScaledTerm 100000000 1274 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1275 : selbergScaledTerm 100000000 1275 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1276 : selbergScaledTerm 100000000 1276 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1277 : selbergScaledTerm 100000000 1277 = 78369 := by
      rw [selbergScaledTerm_of_factors _ _ [1277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1278 : selbergScaledTerm 100000000 1278 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1279 : selbergScaledTerm 100000000 1279 = 78247 := by
      rw [selbergScaledTerm_of_factors _ _ [1279] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1280 : selbergScaledTerm 100000000 1280 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1248 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1248 1 = 80128 := selbergScaledBlock_step b0 h1249
    have b2 : selbergScaledBlock 100000000 1248 2 = 80128 := selbergScaledBlock_step b1 h1250
    have b3 : selbergScaledBlock 100000000 1248 3 = 80128 := selbergScaledBlock_step b2 h1251
    have b4 : selbergScaledBlock 100000000 1248 4 = 80128 := selbergScaledBlock_step b3 h1252
    have b5 : selbergScaledBlock 100000000 1248 5 = 173760 := selbergScaledBlock_step b4 h1253
    have b6 : selbergScaledBlock 100000000 1248 6 = 173760 := selbergScaledBlock_step b5 h1254
    have b7 : selbergScaledBlock 100000000 1248 7 = 273760 := selbergScaledBlock_step b6 h1255
    have b8 : selbergScaledBlock 100000000 1248 8 = 273760 := selbergScaledBlock_step b7 h1256
    have b9 : selbergScaledBlock 100000000 1248 9 = 393377 := selbergScaledBlock_step b8 h1257
    have b10 : selbergScaledBlock 100000000 1248 10 = 393377 := selbergScaledBlock_step b9 h1258
    have b11 : selbergScaledBlock 100000000 1248 11 = 472868 := selbergScaledBlock_step b10 h1259
    have b12 : selbergScaledBlock 100000000 1248 12 = 472868 := selbergScaledBlock_step b11 h1260
    have b13 : selbergScaledBlock 100000000 1248 13 = 559673 := selbergScaledBlock_step b12 h1261
    have b14 : selbergScaledBlock 100000000 1248 14 = 559673 := selbergScaledBlock_step b13 h1262
    have b15 : selbergScaledBlock 100000000 1248 15 = 678720 := selbergScaledBlock_step b14 h1263
    have b16 : selbergScaledBlock 100000000 1248 16 = 678720 := selbergScaledBlock_step b15 h1264
    have b17 : selbergScaledBlock 100000000 1248 17 = 792356 := selbergScaledBlock_step b16 h1265
    have b18 : selbergScaledBlock 100000000 1248 18 = 792356 := selbergScaledBlock_step b17 h1266
    have b19 : selbergScaledBlock 100000000 1248 19 = 884948 := selbergScaledBlock_step b18 h1267
    have b20 : selbergScaledBlock 100000000 1248 20 = 884948 := selbergScaledBlock_step b19 h1268
    have b21 : selbergScaledBlock 100000000 1248 21 = 884948 := selbergScaledBlock_step b20 h1269
    have b22 : selbergScaledBlock 100000000 1248 22 = 884948 := selbergScaledBlock_step b21 h1270
    have b23 : selbergScaledBlock 100000000 1248 23 = 968281 := selbergScaledBlock_step b22 h1271
    have b24 : selbergScaledBlock 100000000 1248 24 = 968281 := selbergScaledBlock_step b23 h1272
    have b25 : selbergScaledBlock 100000000 1248 25 = 1052456 := selbergScaledBlock_step b24 h1273
    have b26 : selbergScaledBlock 100000000 1248 26 = 1052456 := selbergScaledBlock_step b25 h1274
    have b27 : selbergScaledBlock 100000000 1248 27 = 1052456 := selbergScaledBlock_step b26 h1275
    have b28 : selbergScaledBlock 100000000 1248 28 = 1052456 := selbergScaledBlock_step b27 h1276
    have b29 : selbergScaledBlock 100000000 1248 29 = 1130825 := selbergScaledBlock_step b28 h1277
    have b30 : selbergScaledBlock 100000000 1248 30 = 1130825 := selbergScaledBlock_step b29 h1278
    have b31 : selbergScaledBlock 100000000 1248 31 = 1209072 := selbergScaledBlock_step b30 h1279
    have b32 : selbergScaledBlock 100000000 1248 32 = 1209072 := selbergScaledBlock_step b31 h1280
    exact b32
  ·
    have h1281 : selbergScaledTerm 100000000 1281 = 138888 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1282 : selbergScaledTerm 100000000 1282 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1283 : selbergScaledTerm 100000000 1283 = 78003 := by
      rw [selbergScaledTerm_of_factors _ _ [1283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1284 : selbergScaledTerm 100000000 1284 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1285 : selbergScaledTerm 100000000 1285 = 97656 := by
      rw [selbergScaledTerm_of_factors _ _ [5,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1286 : selbergScaledTerm 100000000 1286 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1287 : selbergScaledTerm 100000000 1287 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1288 : selbergScaledTerm 100000000 1288 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1289 : selbergScaledTerm 100000000 1289 = 77639 := by
      rw [selbergScaledTerm_of_factors _ _ [1289] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1290 : selbergScaledTerm 100000000 1290 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1291 : selbergScaledTerm 100000000 1291 = 77519 := by
      rw [selbergScaledTerm_of_factors _ _ [1291] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1292 : selbergScaledTerm 100000000 1292 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1293 : selbergScaledTerm 100000000 1293 = 116279 := by
      rw [selbergScaledTerm_of_factors _ _ [3,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1294 : selbergScaledTerm 100000000 1294 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1295 : selbergScaledTerm 100000000 1295 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1296 : selbergScaledTerm 100000000 1296 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1297 : selbergScaledTerm 100000000 1297 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [1297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1298 : selbergScaledTerm 100000000 1298 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1299 : selbergScaledTerm 100000000 1299 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [3,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1300 : selbergScaledTerm 100000000 1300 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1301 : selbergScaledTerm 100000000 1301 = 76923 := by
      rw [selbergScaledTerm_of_factors _ _ [1301] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1302 : selbergScaledTerm 100000000 1302 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1303 : selbergScaledTerm 100000000 1303 = 76804 := by
      rw [selbergScaledTerm_of_factors _ _ [1303] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1304 : selbergScaledTerm 100000000 1304 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1305 : selbergScaledTerm 100000000 1305 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1306 : selbergScaledTerm 100000000 1306 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1307 : selbergScaledTerm 100000000 1307 = 76569 := by
      rw [selbergScaledTerm_of_factors _ _ [1307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1308 : selbergScaledTerm 100000000 1308 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1309 : selbergScaledTerm 100000000 1309 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1310 : selbergScaledTerm 100000000 1310 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1311 : selbergScaledTerm 100000000 1311 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1312 : selbergScaledTerm 100000000 1312 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1280 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1280 1 = 138888 := selbergScaledBlock_step b0 h1281
    have b2 : selbergScaledBlock 100000000 1280 2 = 138888 := selbergScaledBlock_step b1 h1282
    have b3 : selbergScaledBlock 100000000 1280 3 = 216891 := selbergScaledBlock_step b2 h1283
    have b4 : selbergScaledBlock 100000000 1280 4 = 216891 := selbergScaledBlock_step b3 h1284
    have b5 : selbergScaledBlock 100000000 1280 5 = 314547 := selbergScaledBlock_step b4 h1285
    have b6 : selbergScaledBlock 100000000 1280 6 = 314547 := selbergScaledBlock_step b5 h1286
    have b7 : selbergScaledBlock 100000000 1280 7 = 314547 := selbergScaledBlock_step b6 h1287
    have b8 : selbergScaledBlock 100000000 1280 8 = 314547 := selbergScaledBlock_step b7 h1288
    have b9 : selbergScaledBlock 100000000 1280 9 = 392186 := selbergScaledBlock_step b8 h1289
    have b10 : selbergScaledBlock 100000000 1280 10 = 392186 := selbergScaledBlock_step b9 h1290
    have b11 : selbergScaledBlock 100000000 1280 11 = 469705 := selbergScaledBlock_step b10 h1291
    have b12 : selbergScaledBlock 100000000 1280 12 = 469705 := selbergScaledBlock_step b11 h1292
    have b13 : selbergScaledBlock 100000000 1280 13 = 585984 := selbergScaledBlock_step b12 h1293
    have b14 : selbergScaledBlock 100000000 1280 14 = 585984 := selbergScaledBlock_step b13 h1294
    have b15 : selbergScaledBlock 100000000 1280 15 = 701724 := selbergScaledBlock_step b14 h1295
    have b16 : selbergScaledBlock 100000000 1280 16 = 701724 := selbergScaledBlock_step b15 h1296
    have b17 : selbergScaledBlock 100000000 1280 17 = 778884 := selbergScaledBlock_step b16 h1297
    have b18 : selbergScaledBlock 100000000 1280 18 = 778884 := selbergScaledBlock_step b17 h1298
    have b19 : selbergScaledBlock 100000000 1280 19 = 894624 := selbergScaledBlock_step b18 h1299
    have b20 : selbergScaledBlock 100000000 1280 20 = 894624 := selbergScaledBlock_step b19 h1300
    have b21 : selbergScaledBlock 100000000 1280 21 = 971547 := selbergScaledBlock_step b20 h1301
    have b22 : selbergScaledBlock 100000000 1280 22 = 971547 := selbergScaledBlock_step b21 h1302
    have b23 : selbergScaledBlock 100000000 1280 23 = 1048351 := selbergScaledBlock_step b22 h1303
    have b24 : selbergScaledBlock 100000000 1280 24 = 1048351 := selbergScaledBlock_step b23 h1304
    have b25 : selbergScaledBlock 100000000 1280 25 = 1048351 := selbergScaledBlock_step b24 h1305
    have b26 : selbergScaledBlock 100000000 1280 26 = 1048351 := selbergScaledBlock_step b25 h1306
    have b27 : selbergScaledBlock 100000000 1280 27 = 1124920 := selbergScaledBlock_step b26 h1307
    have b28 : selbergScaledBlock 100000000 1280 28 = 1124920 := selbergScaledBlock_step b27 h1308
    have b29 : selbergScaledBlock 100000000 1280 29 = 1229086 := selbergScaledBlock_step b28 h1309
    have b30 : selbergScaledBlock 100000000 1280 30 = 1229086 := selbergScaledBlock_step b29 h1310
    have b31 : selbergScaledBlock 100000000 1280 31 = 1355348 := selbergScaledBlock_step b30 h1311
    have b32 : selbergScaledBlock 100000000 1280 32 = 1355348 := selbergScaledBlock_step b31 h1312
    exact b32
  ·
    have h1313 : selbergScaledTerm 100000000 1313 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [13,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1314 : selbergScaledTerm 100000000 1314 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1315 : selbergScaledTerm 100000000 1315 = 95419 := by
      rw [selbergScaledTerm_of_factors _ _ [5,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1316 : selbergScaledTerm 100000000 1316 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1317 : selbergScaledTerm 100000000 1317 = 114155 := by
      rw [selbergScaledTerm_of_factors _ _ [3,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1318 : selbergScaledTerm 100000000 1318 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1319 : selbergScaledTerm 100000000 1319 = 75872 := by
      rw [selbergScaledTerm_of_factors _ _ [1319] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1320 : selbergScaledTerm 100000000 1320 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1321 : selbergScaledTerm 100000000 1321 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [1321] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1322 : selbergScaledTerm 100000000 1322 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1323 : selbergScaledTerm 100000000 1323 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1324 : selbergScaledTerm 100000000 1324 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1325 : selbergScaledTerm 100000000 1325 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1326 : selbergScaledTerm 100000000 1326 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1327 : selbergScaledTerm 100000000 1327 = 75414 := by
      rw [selbergScaledTerm_of_factors _ _ [1327] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1328 : selbergScaledTerm 100000000 1328 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1329 : selbergScaledTerm 100000000 1329 = 113122 := by
      rw [selbergScaledTerm_of_factors _ _ [3,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1330 : selbergScaledTerm 100000000 1330 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1331 : selbergScaledTerm 100000000 1331 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1332 : selbergScaledTerm 100000000 1332 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1333 : selbergScaledTerm 100000000 1333 = 79365 := by
      rw [selbergScaledTerm_of_factors _ _ [31,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1334 : selbergScaledTerm 100000000 1334 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1335 : selbergScaledTerm 100000000 1335 = 142045 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1336 : selbergScaledTerm 100000000 1336 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1337 : selbergScaledTerm 100000000 1337 = 87719 := by
      rw [selbergScaledTerm_of_factors _ _ [7,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1338 : selbergScaledTerm 100000000 1338 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1339 : selbergScaledTerm 100000000 1339 = 81699 := by
      rw [selbergScaledTerm_of_factors _ _ [13,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1340 : selbergScaledTerm 100000000 1340 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1341 : selbergScaledTerm 100000000 1341 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1342 : selbergScaledTerm 100000000 1342 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1343 : selbergScaledTerm 100000000 1343 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [17,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1344 : selbergScaledTerm 100000000 1344 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1312 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1312 1 = 83333 := selbergScaledBlock_step b0 h1313
    have b2 : selbergScaledBlock 100000000 1312 2 = 83333 := selbergScaledBlock_step b1 h1314
    have b3 : selbergScaledBlock 100000000 1312 3 = 178752 := selbergScaledBlock_step b2 h1315
    have b4 : selbergScaledBlock 100000000 1312 4 = 178752 := selbergScaledBlock_step b3 h1316
    have b5 : selbergScaledBlock 100000000 1312 5 = 292907 := selbergScaledBlock_step b4 h1317
    have b6 : selbergScaledBlock 100000000 1312 6 = 292907 := selbergScaledBlock_step b5 h1318
    have b7 : selbergScaledBlock 100000000 1312 7 = 368779 := selbergScaledBlock_step b6 h1319
    have b8 : selbergScaledBlock 100000000 1312 8 = 368779 := selbergScaledBlock_step b7 h1320
    have b9 : selbergScaledBlock 100000000 1312 9 = 444536 := selbergScaledBlock_step b8 h1321
    have b10 : selbergScaledBlock 100000000 1312 10 = 444536 := selbergScaledBlock_step b9 h1322
    have b11 : selbergScaledBlock 100000000 1312 11 = 444536 := selbergScaledBlock_step b10 h1323
    have b12 : selbergScaledBlock 100000000 1312 12 = 444536 := selbergScaledBlock_step b11 h1324
    have b13 : selbergScaledBlock 100000000 1312 13 = 444536 := selbergScaledBlock_step b12 h1325
    have b14 : selbergScaledBlock 100000000 1312 14 = 444536 := selbergScaledBlock_step b13 h1326
    have b15 : selbergScaledBlock 100000000 1312 15 = 519950 := selbergScaledBlock_step b14 h1327
    have b16 : selbergScaledBlock 100000000 1312 16 = 519950 := selbergScaledBlock_step b15 h1328
    have b17 : selbergScaledBlock 100000000 1312 17 = 633072 := selbergScaledBlock_step b16 h1329
    have b18 : selbergScaledBlock 100000000 1312 18 = 633072 := selbergScaledBlock_step b17 h1330
    have b19 : selbergScaledBlock 100000000 1312 19 = 633072 := selbergScaledBlock_step b18 h1331
    have b20 : selbergScaledBlock 100000000 1312 20 = 633072 := selbergScaledBlock_step b19 h1332
    have b21 : selbergScaledBlock 100000000 1312 21 = 712437 := selbergScaledBlock_step b20 h1333
    have b22 : selbergScaledBlock 100000000 1312 22 = 712437 := selbergScaledBlock_step b21 h1334
    have b23 : selbergScaledBlock 100000000 1312 23 = 854482 := selbergScaledBlock_step b22 h1335
    have b24 : selbergScaledBlock 100000000 1312 24 = 854482 := selbergScaledBlock_step b23 h1336
    have b25 : selbergScaledBlock 100000000 1312 25 = 942201 := selbergScaledBlock_step b24 h1337
    have b26 : selbergScaledBlock 100000000 1312 26 = 942201 := selbergScaledBlock_step b25 h1338
    have b27 : selbergScaledBlock 100000000 1312 27 = 1023900 := selbergScaledBlock_step b26 h1339
    have b28 : selbergScaledBlock 100000000 1312 28 = 1023900 := selbergScaledBlock_step b27 h1340
    have b29 : selbergScaledBlock 100000000 1312 29 = 1023900 := selbergScaledBlock_step b28 h1341
    have b30 : selbergScaledBlock 100000000 1312 30 = 1023900 := selbergScaledBlock_step b29 h1342
    have b31 : selbergScaledBlock 100000000 1312 31 = 1104028 := selbergScaledBlock_step b30 h1343
    have b32 : selbergScaledBlock 100000000 1312 32 = 1104028 := selbergScaledBlock_step b31 h1344
    exact b32
  ·
    have h1345 : selbergScaledTerm 100000000 1345 = 93283 := by
      rw [selbergScaledTerm_of_factors _ _ [5,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1346 : selbergScaledTerm 100000000 1346 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1347 : selbergScaledTerm 100000000 1347 = 111607 := by
      rw [selbergScaledTerm_of_factors _ _ [3,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1348 : selbergScaledTerm 100000000 1348 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1349 : selbergScaledTerm 100000000 1349 = 79365 := by
      rw [selbergScaledTerm_of_factors _ _ [19,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1350 : selbergScaledTerm 100000000 1350 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1351 : selbergScaledTerm 100000000 1351 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [7,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1352 : selbergScaledTerm 100000000 1352 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1353 : selbergScaledTerm 100000000 1353 = 125000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1354 : selbergScaledTerm 100000000 1354 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1355 : selbergScaledTerm 100000000 1355 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [5,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1356 : selbergScaledTerm 100000000 1356 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1357 : selbergScaledTerm 100000000 1357 = 78369 := by
      rw [selbergScaledTerm_of_factors _ _ [23,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1358 : selbergScaledTerm 100000000 1358 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1359 : selbergScaledTerm 100000000 1359 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1360 : selbergScaledTerm 100000000 1360 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1361 : selbergScaledTerm 100000000 1361 = 73529 := by
      rw [selbergScaledTerm_of_factors _ _ [1361] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1362 : selbergScaledTerm 100000000 1362 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1363 : selbergScaledTerm 100000000 1363 = 77639 := by
      rw [selbergScaledTerm_of_factors _ _ [29,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1364 : selbergScaledTerm 100000000 1364 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1365 : selbergScaledTerm 100000000 1365 = 173611 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1366 : selbergScaledTerm 100000000 1366 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1367 : selbergScaledTerm 100000000 1367 = 73206 := by
      rw [selbergScaledTerm_of_factors _ _ [1367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1368 : selbergScaledTerm 100000000 1368 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1369 : selbergScaledTerm 100000000 1369 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [37,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1370 : selbergScaledTerm 100000000 1370 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1371 : selbergScaledTerm 100000000 1371 = 109649 := by
      rw [selbergScaledTerm_of_factors _ _ [3,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1372 : selbergScaledTerm 100000000 1372 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1373 : selbergScaledTerm 100000000 1373 = 72886 := by
      rw [selbergScaledTerm_of_factors _ _ [1373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1374 : selbergScaledTerm 100000000 1374 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1375 : selbergScaledTerm 100000000 1375 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1376 : selbergScaledTerm 100000000 1376 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1344 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1344 1 = 93283 := selbergScaledBlock_step b0 h1345
    have b2 : selbergScaledBlock 100000000 1344 2 = 93283 := selbergScaledBlock_step b1 h1346
    have b3 : selbergScaledBlock 100000000 1344 3 = 204890 := selbergScaledBlock_step b2 h1347
    have b4 : selbergScaledBlock 100000000 1344 4 = 204890 := selbergScaledBlock_step b3 h1348
    have b5 : selbergScaledBlock 100000000 1344 5 = 284255 := selbergScaledBlock_step b4 h1349
    have b6 : selbergScaledBlock 100000000 1344 6 = 284255 := selbergScaledBlock_step b5 h1350
    have b7 : selbergScaledBlock 100000000 1344 7 = 371060 := selbergScaledBlock_step b6 h1351
    have b8 : selbergScaledBlock 100000000 1344 8 = 371060 := selbergScaledBlock_step b7 h1352
    have b9 : selbergScaledBlock 100000000 1344 9 = 496060 := selbergScaledBlock_step b8 h1353
    have b10 : selbergScaledBlock 100000000 1344 10 = 496060 := selbergScaledBlock_step b9 h1354
    have b11 : selbergScaledBlock 100000000 1344 11 = 588652 := selbergScaledBlock_step b10 h1355
    have b12 : selbergScaledBlock 100000000 1344 12 = 588652 := selbergScaledBlock_step b11 h1356
    have b13 : selbergScaledBlock 100000000 1344 13 = 667021 := selbergScaledBlock_step b12 h1357
    have b14 : selbergScaledBlock 100000000 1344 14 = 667021 := selbergScaledBlock_step b13 h1358
    have b15 : selbergScaledBlock 100000000 1344 15 = 667021 := selbergScaledBlock_step b14 h1359
    have b16 : selbergScaledBlock 100000000 1344 16 = 667021 := selbergScaledBlock_step b15 h1360
    have b17 : selbergScaledBlock 100000000 1344 17 = 740550 := selbergScaledBlock_step b16 h1361
    have b18 : selbergScaledBlock 100000000 1344 18 = 740550 := selbergScaledBlock_step b17 h1362
    have b19 : selbergScaledBlock 100000000 1344 19 = 818189 := selbergScaledBlock_step b18 h1363
    have b20 : selbergScaledBlock 100000000 1344 20 = 818189 := selbergScaledBlock_step b19 h1364
    have b21 : selbergScaledBlock 100000000 1344 21 = 991800 := selbergScaledBlock_step b20 h1365
    have b22 : selbergScaledBlock 100000000 1344 22 = 991800 := selbergScaledBlock_step b21 h1366
    have b23 : selbergScaledBlock 100000000 1344 23 = 1065006 := selbergScaledBlock_step b22 h1367
    have b24 : selbergScaledBlock 100000000 1344 24 = 1065006 := selbergScaledBlock_step b23 h1368
    have b25 : selbergScaledBlock 100000000 1344 25 = 1065006 := selbergScaledBlock_step b24 h1369
    have b26 : selbergScaledBlock 100000000 1344 26 = 1065006 := selbergScaledBlock_step b25 h1370
    have b27 : selbergScaledBlock 100000000 1344 27 = 1174655 := selbergScaledBlock_step b26 h1371
    have b28 : selbergScaledBlock 100000000 1344 28 = 1174655 := selbergScaledBlock_step b27 h1372
    have b29 : selbergScaledBlock 100000000 1344 29 = 1247541 := selbergScaledBlock_step b28 h1373
    have b30 : selbergScaledBlock 100000000 1344 30 = 1247541 := selbergScaledBlock_step b29 h1374
    have b31 : selbergScaledBlock 100000000 1344 31 = 1247541 := selbergScaledBlock_step b30 h1375
    have b32 : selbergScaledBlock 100000000 1344 32 = 1247541 := selbergScaledBlock_step b31 h1376
    exact b32

end Subcubic.SelbergFinite
