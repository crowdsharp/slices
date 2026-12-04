import Subcubic.Wheel210UpsilonPrefixPart06

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_08 :
    wheelUpsilonUpperBlock 100000000 1120 32 = 766326628 ∧
    wheelUpsilonUpperBlock 100000000 1152 32 = 757083311 ∧
    wheelUpsilonUpperBlock 100000000 1184 32 = 751104615 ∧
    wheelUpsilonUpperBlock 100000000 1216 32 = 964114894 ∧
    wheelUpsilonUpperBlock 100000000 1248 32 = 746207814 ∧
    wheelUpsilonUpperBlock 100000000 1280 32 = 701081244 ∧
    wheelUpsilonUpperBlock 100000000 1312 8 = 219151747 ∧
    wheelUpsilonUpperBlock 100000000 1320 24 = 546387243 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1121 : wheelUpsilonUpperTerm 100000000 1121 = 114942529 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1122 : wheelUpsilonUpperTerm 100000000 1122 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1123 : wheelUpsilonUpperTerm 100000000 1123 = 100178254 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1123] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1124 : wheelUpsilonUpperTerm 100000000 1124 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1125 : wheelUpsilonUpperTerm 100000000 1125 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1126 : wheelUpsilonUpperTerm 100000000 1126 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1127 : wheelUpsilonUpperTerm 100000000 1127 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1128 : wheelUpsilonUpperTerm 100000000 1128 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1129 : wheelUpsilonUpperTerm 100000000 1129 = 100177305 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1130 : wheelUpsilonUpperTerm 100000000 1130 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1131 : wheelUpsilonUpperTerm 100000000 1131 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1132 : wheelUpsilonUpperTerm 100000000 1132 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1133 : wheelUpsilonUpperTerm 100000000 1133 = 122352942 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1134 : wheelUpsilonUpperTerm 100000000 1134 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1135 : wheelUpsilonUpperTerm 100000000 1135 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1136 : wheelUpsilonUpperTerm 100000000 1136 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1137 : wheelUpsilonUpperTerm 100000000 1137 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1138 : wheelUpsilonUpperTerm 100000000 1138 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1139 : wheelUpsilonUpperTerm 100000000 1139 = 115909091 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1140 : wheelUpsilonUpperTerm 100000000 1140 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1141 : wheelUpsilonUpperTerm 100000000 1141 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1142 : wheelUpsilonUpperTerm 100000000 1142 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1143 : wheelUpsilonUpperTerm 100000000 1143 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1144 : wheelUpsilonUpperTerm 100000000 1144 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1145 : wheelUpsilonUpperTerm 100000000 1145 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1146 : wheelUpsilonUpperTerm 100000000 1146 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1147 : wheelUpsilonUpperTerm 100000000 1147 = 112592593 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1148 : wheelUpsilonUpperTerm 100000000 1148 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1149 : wheelUpsilonUpperTerm 100000000 1149 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1150 : wheelUpsilonUpperTerm 100000000 1150 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1151 : wheelUpsilonUpperTerm 100000000 1151 = 100173914 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1152 : wheelUpsilonUpperTerm 100000000 1152 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1120 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1120 1 = 114942529 := wheelUpsilonUpperBlock_step b0 h1121
    have b2 : wheelUpsilonUpperBlock 100000000 1120 2 = 114942529 := wheelUpsilonUpperBlock_step b1 h1122
    have b3 : wheelUpsilonUpperBlock 100000000 1120 3 = 215120783 := wheelUpsilonUpperBlock_step b2 h1123
    have b4 : wheelUpsilonUpperBlock 100000000 1120 4 = 215120783 := wheelUpsilonUpperBlock_step b3 h1124
    have b5 : wheelUpsilonUpperBlock 100000000 1120 5 = 215120783 := wheelUpsilonUpperBlock_step b4 h1125
    have b6 : wheelUpsilonUpperBlock 100000000 1120 6 = 215120783 := wheelUpsilonUpperBlock_step b5 h1126
    have b7 : wheelUpsilonUpperBlock 100000000 1120 7 = 215120783 := wheelUpsilonUpperBlock_step b6 h1127
    have b8 : wheelUpsilonUpperBlock 100000000 1120 8 = 215120783 := wheelUpsilonUpperBlock_step b7 h1128
    have b9 : wheelUpsilonUpperBlock 100000000 1120 9 = 315298088 := wheelUpsilonUpperBlock_step b8 h1129
    have b10 : wheelUpsilonUpperBlock 100000000 1120 10 = 315298088 := wheelUpsilonUpperBlock_step b9 h1130
    have b11 : wheelUpsilonUpperBlock 100000000 1120 11 = 315298088 := wheelUpsilonUpperBlock_step b10 h1131
    have b12 : wheelUpsilonUpperBlock 100000000 1120 12 = 315298088 := wheelUpsilonUpperBlock_step b11 h1132
    have b13 : wheelUpsilonUpperBlock 100000000 1120 13 = 437651030 := wheelUpsilonUpperBlock_step b12 h1133
    have b14 : wheelUpsilonUpperBlock 100000000 1120 14 = 437651030 := wheelUpsilonUpperBlock_step b13 h1134
    have b15 : wheelUpsilonUpperBlock 100000000 1120 15 = 437651030 := wheelUpsilonUpperBlock_step b14 h1135
    have b16 : wheelUpsilonUpperBlock 100000000 1120 16 = 437651030 := wheelUpsilonUpperBlock_step b15 h1136
    have b17 : wheelUpsilonUpperBlock 100000000 1120 17 = 437651030 := wheelUpsilonUpperBlock_step b16 h1137
    have b18 : wheelUpsilonUpperBlock 100000000 1120 18 = 437651030 := wheelUpsilonUpperBlock_step b17 h1138
    have b19 : wheelUpsilonUpperBlock 100000000 1120 19 = 553560121 := wheelUpsilonUpperBlock_step b18 h1139
    have b20 : wheelUpsilonUpperBlock 100000000 1120 20 = 553560121 := wheelUpsilonUpperBlock_step b19 h1140
    have b21 : wheelUpsilonUpperBlock 100000000 1120 21 = 553560121 := wheelUpsilonUpperBlock_step b20 h1141
    have b22 : wheelUpsilonUpperBlock 100000000 1120 22 = 553560121 := wheelUpsilonUpperBlock_step b21 h1142
    have b23 : wheelUpsilonUpperBlock 100000000 1120 23 = 553560121 := wheelUpsilonUpperBlock_step b22 h1143
    have b24 : wheelUpsilonUpperBlock 100000000 1120 24 = 553560121 := wheelUpsilonUpperBlock_step b23 h1144
    have b25 : wheelUpsilonUpperBlock 100000000 1120 25 = 553560121 := wheelUpsilonUpperBlock_step b24 h1145
    have b26 : wheelUpsilonUpperBlock 100000000 1120 26 = 553560121 := wheelUpsilonUpperBlock_step b25 h1146
    have b27 : wheelUpsilonUpperBlock 100000000 1120 27 = 666152714 := wheelUpsilonUpperBlock_step b26 h1147
    have b28 : wheelUpsilonUpperBlock 100000000 1120 28 = 666152714 := wheelUpsilonUpperBlock_step b27 h1148
    have b29 : wheelUpsilonUpperBlock 100000000 1120 29 = 666152714 := wheelUpsilonUpperBlock_step b28 h1149
    have b30 : wheelUpsilonUpperBlock 100000000 1120 30 = 666152714 := wheelUpsilonUpperBlock_step b29 h1150
    have b31 : wheelUpsilonUpperBlock 100000000 1120 31 = 766326628 := wheelUpsilonUpperBlock_step b30 h1151
    have b32 : wheelUpsilonUpperBlock 100000000 1120 32 = 766326628 := wheelUpsilonUpperBlock_step b31 h1152
    exact b32
  ·
    have h1153 : wheelUpsilonUpperTerm 100000000 1153 = 100173612 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1154 : wheelUpsilonUpperTerm 100000000 1154 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1155 : wheelUpsilonUpperTerm 100000000 1155 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1156 : wheelUpsilonUpperTerm 100000000 1156 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1157 : wheelUpsilonUpperTerm 100000000 1157 = 119318182 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1158 : wheelUpsilonUpperTerm 100000000 1158 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1159 : wheelUpsilonUpperTerm 100000000 1159 = 114814815 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1160 : wheelUpsilonUpperTerm 100000000 1160 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1161 : wheelUpsilonUpperTerm 100000000 1161 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1162 : wheelUpsilonUpperTerm 100000000 1162 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1163 : wheelUpsilonUpperTerm 100000000 1163 = 100172118 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1164 : wheelUpsilonUpperTerm 100000000 1164 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1165 : wheelUpsilonUpperTerm 100000000 1165 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1166 : wheelUpsilonUpperTerm 100000000 1166 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1167 : wheelUpsilonUpperTerm 100000000 1167 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1168 : wheelUpsilonUpperTerm 100000000 1168 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1169 : wheelUpsilonUpperTerm 100000000 1169 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1170 : wheelUpsilonUpperTerm 100000000 1170 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1171 : wheelUpsilonUpperTerm 100000000 1171 = 100170941 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1171] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1172 : wheelUpsilonUpperTerm 100000000 1172 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1173 : wheelUpsilonUpperTerm 100000000 1173 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1174 : wheelUpsilonUpperTerm 100000000 1174 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1175 : wheelUpsilonUpperTerm 100000000 1175 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1176 : wheelUpsilonUpperTerm 100000000 1176 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1177 : wheelUpsilonUpperTerm 100000000 1177 = 122264151 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1178 : wheelUpsilonUpperTerm 100000000 1178 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1179 : wheelUpsilonUpperTerm 100000000 1179 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1180 : wheelUpsilonUpperTerm 100000000 1180 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1181 : wheelUpsilonUpperTerm 100000000 1181 = 100169492 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1182 : wheelUpsilonUpperTerm 100000000 1182 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1183 : wheelUpsilonUpperTerm 100000000 1183 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1184 : wheelUpsilonUpperTerm 100000000 1184 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1152 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1152 1 = 100173612 := wheelUpsilonUpperBlock_step b0 h1153
    have b2 : wheelUpsilonUpperBlock 100000000 1152 2 = 100173612 := wheelUpsilonUpperBlock_step b1 h1154
    have b3 : wheelUpsilonUpperBlock 100000000 1152 3 = 100173612 := wheelUpsilonUpperBlock_step b2 h1155
    have b4 : wheelUpsilonUpperBlock 100000000 1152 4 = 100173612 := wheelUpsilonUpperBlock_step b3 h1156
    have b5 : wheelUpsilonUpperBlock 100000000 1152 5 = 219491794 := wheelUpsilonUpperBlock_step b4 h1157
    have b6 : wheelUpsilonUpperBlock 100000000 1152 6 = 219491794 := wheelUpsilonUpperBlock_step b5 h1158
    have b7 : wheelUpsilonUpperBlock 100000000 1152 7 = 334306609 := wheelUpsilonUpperBlock_step b6 h1159
    have b8 : wheelUpsilonUpperBlock 100000000 1152 8 = 334306609 := wheelUpsilonUpperBlock_step b7 h1160
    have b9 : wheelUpsilonUpperBlock 100000000 1152 9 = 334306609 := wheelUpsilonUpperBlock_step b8 h1161
    have b10 : wheelUpsilonUpperBlock 100000000 1152 10 = 334306609 := wheelUpsilonUpperBlock_step b9 h1162
    have b11 : wheelUpsilonUpperBlock 100000000 1152 11 = 434478727 := wheelUpsilonUpperBlock_step b10 h1163
    have b12 : wheelUpsilonUpperBlock 100000000 1152 12 = 434478727 := wheelUpsilonUpperBlock_step b11 h1164
    have b13 : wheelUpsilonUpperBlock 100000000 1152 13 = 434478727 := wheelUpsilonUpperBlock_step b12 h1165
    have b14 : wheelUpsilonUpperBlock 100000000 1152 14 = 434478727 := wheelUpsilonUpperBlock_step b13 h1166
    have b15 : wheelUpsilonUpperBlock 100000000 1152 15 = 434478727 := wheelUpsilonUpperBlock_step b14 h1167
    have b16 : wheelUpsilonUpperBlock 100000000 1152 16 = 434478727 := wheelUpsilonUpperBlock_step b15 h1168
    have b17 : wheelUpsilonUpperBlock 100000000 1152 17 = 434478727 := wheelUpsilonUpperBlock_step b16 h1169
    have b18 : wheelUpsilonUpperBlock 100000000 1152 18 = 434478727 := wheelUpsilonUpperBlock_step b17 h1170
    have b19 : wheelUpsilonUpperBlock 100000000 1152 19 = 534649668 := wheelUpsilonUpperBlock_step b18 h1171
    have b20 : wheelUpsilonUpperBlock 100000000 1152 20 = 534649668 := wheelUpsilonUpperBlock_step b19 h1172
    have b21 : wheelUpsilonUpperBlock 100000000 1152 21 = 534649668 := wheelUpsilonUpperBlock_step b20 h1173
    have b22 : wheelUpsilonUpperBlock 100000000 1152 22 = 534649668 := wheelUpsilonUpperBlock_step b21 h1174
    have b23 : wheelUpsilonUpperBlock 100000000 1152 23 = 534649668 := wheelUpsilonUpperBlock_step b22 h1175
    have b24 : wheelUpsilonUpperBlock 100000000 1152 24 = 534649668 := wheelUpsilonUpperBlock_step b23 h1176
    have b25 : wheelUpsilonUpperBlock 100000000 1152 25 = 656913819 := wheelUpsilonUpperBlock_step b24 h1177
    have b26 : wheelUpsilonUpperBlock 100000000 1152 26 = 656913819 := wheelUpsilonUpperBlock_step b25 h1178
    have b27 : wheelUpsilonUpperBlock 100000000 1152 27 = 656913819 := wheelUpsilonUpperBlock_step b26 h1179
    have b28 : wheelUpsilonUpperBlock 100000000 1152 28 = 656913819 := wheelUpsilonUpperBlock_step b27 h1180
    have b29 : wheelUpsilonUpperBlock 100000000 1152 29 = 757083311 := wheelUpsilonUpperBlock_step b28 h1181
    have b30 : wheelUpsilonUpperBlock 100000000 1152 30 = 757083311 := wheelUpsilonUpperBlock_step b29 h1182
    have b31 : wheelUpsilonUpperBlock 100000000 1152 31 = 757083311 := wheelUpsilonUpperBlock_step b30 h1183
    have b32 : wheelUpsilonUpperBlock 100000000 1152 32 = 757083311 := wheelUpsilonUpperBlock_step b31 h1184
    exact b32
  ·
    have h1185 : wheelUpsilonUpperTerm 100000000 1185 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1186 : wheelUpsilonUpperTerm 100000000 1186 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1187 : wheelUpsilonUpperTerm 100000000 1187 = 100168635 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1188 : wheelUpsilonUpperTerm 100000000 1188 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1189 : wheelUpsilonUpperTerm 100000000 1189 = 112500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1190 : wheelUpsilonUpperTerm 100000000 1190 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1191 : wheelUpsilonUpperTerm 100000000 1191 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1192 : wheelUpsilonUpperTerm 100000000 1192 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1193 : wheelUpsilonUpperTerm 100000000 1193 = 100167786 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1194 : wheelUpsilonUpperTerm 100000000 1194 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1195 : wheelUpsilonUpperTerm 100000000 1195 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1196 : wheelUpsilonUpperTerm 100000000 1196 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1197 : wheelUpsilonUpperTerm 100000000 1197 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1198 : wheelUpsilonUpperTerm 100000000 1198 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1199 : wheelUpsilonUpperTerm 100000000 1199 = 122222223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1200 : wheelUpsilonUpperTerm 100000000 1200 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1201 : wheelUpsilonUpperTerm 100000000 1201 = 100166667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1201] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1202 : wheelUpsilonUpperTerm 100000000 1202 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1203 : wheelUpsilonUpperTerm 100000000 1203 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1204 : wheelUpsilonUpperTerm 100000000 1204 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1205 : wheelUpsilonUpperTerm 100000000 1205 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1206 : wheelUpsilonUpperTerm 100000000 1206 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1207 : wheelUpsilonUpperTerm 100000000 1207 = 115714286 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1208 : wheelUpsilonUpperTerm 100000000 1208 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1209 : wheelUpsilonUpperTerm 100000000 1209 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1210 : wheelUpsilonUpperTerm 100000000 1210 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1211 : wheelUpsilonUpperTerm 100000000 1211 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1212 : wheelUpsilonUpperTerm 100000000 1212 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1213 : wheelUpsilonUpperTerm 100000000 1213 = 100165017 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1214 : wheelUpsilonUpperTerm 100000000 1214 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1215 : wheelUpsilonUpperTerm 100000000 1215 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1216 : wheelUpsilonUpperTerm 100000000 1216 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1184 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1184 1 = 0 := wheelUpsilonUpperBlock_step b0 h1185
    have b2 : wheelUpsilonUpperBlock 100000000 1184 2 = 0 := wheelUpsilonUpperBlock_step b1 h1186
    have b3 : wheelUpsilonUpperBlock 100000000 1184 3 = 100168635 := wheelUpsilonUpperBlock_step b2 h1187
    have b4 : wheelUpsilonUpperBlock 100000000 1184 4 = 100168635 := wheelUpsilonUpperBlock_step b3 h1188
    have b5 : wheelUpsilonUpperBlock 100000000 1184 5 = 212668636 := wheelUpsilonUpperBlock_step b4 h1189
    have b6 : wheelUpsilonUpperBlock 100000000 1184 6 = 212668636 := wheelUpsilonUpperBlock_step b5 h1190
    have b7 : wheelUpsilonUpperBlock 100000000 1184 7 = 212668636 := wheelUpsilonUpperBlock_step b6 h1191
    have b8 : wheelUpsilonUpperBlock 100000000 1184 8 = 212668636 := wheelUpsilonUpperBlock_step b7 h1192
    have b9 : wheelUpsilonUpperBlock 100000000 1184 9 = 312836422 := wheelUpsilonUpperBlock_step b8 h1193
    have b10 : wheelUpsilonUpperBlock 100000000 1184 10 = 312836422 := wheelUpsilonUpperBlock_step b9 h1194
    have b11 : wheelUpsilonUpperBlock 100000000 1184 11 = 312836422 := wheelUpsilonUpperBlock_step b10 h1195
    have b12 : wheelUpsilonUpperBlock 100000000 1184 12 = 312836422 := wheelUpsilonUpperBlock_step b11 h1196
    have b13 : wheelUpsilonUpperBlock 100000000 1184 13 = 312836422 := wheelUpsilonUpperBlock_step b12 h1197
    have b14 : wheelUpsilonUpperBlock 100000000 1184 14 = 312836422 := wheelUpsilonUpperBlock_step b13 h1198
    have b15 : wheelUpsilonUpperBlock 100000000 1184 15 = 435058645 := wheelUpsilonUpperBlock_step b14 h1199
    have b16 : wheelUpsilonUpperBlock 100000000 1184 16 = 435058645 := wheelUpsilonUpperBlock_step b15 h1200
    have b17 : wheelUpsilonUpperBlock 100000000 1184 17 = 535225312 := wheelUpsilonUpperBlock_step b16 h1201
    have b18 : wheelUpsilonUpperBlock 100000000 1184 18 = 535225312 := wheelUpsilonUpperBlock_step b17 h1202
    have b19 : wheelUpsilonUpperBlock 100000000 1184 19 = 535225312 := wheelUpsilonUpperBlock_step b18 h1203
    have b20 : wheelUpsilonUpperBlock 100000000 1184 20 = 535225312 := wheelUpsilonUpperBlock_step b19 h1204
    have b21 : wheelUpsilonUpperBlock 100000000 1184 21 = 535225312 := wheelUpsilonUpperBlock_step b20 h1205
    have b22 : wheelUpsilonUpperBlock 100000000 1184 22 = 535225312 := wheelUpsilonUpperBlock_step b21 h1206
    have b23 : wheelUpsilonUpperBlock 100000000 1184 23 = 650939598 := wheelUpsilonUpperBlock_step b22 h1207
    have b24 : wheelUpsilonUpperBlock 100000000 1184 24 = 650939598 := wheelUpsilonUpperBlock_step b23 h1208
    have b25 : wheelUpsilonUpperBlock 100000000 1184 25 = 650939598 := wheelUpsilonUpperBlock_step b24 h1209
    have b26 : wheelUpsilonUpperBlock 100000000 1184 26 = 650939598 := wheelUpsilonUpperBlock_step b25 h1210
    have b27 : wheelUpsilonUpperBlock 100000000 1184 27 = 650939598 := wheelUpsilonUpperBlock_step b26 h1211
    have b28 : wheelUpsilonUpperBlock 100000000 1184 28 = 650939598 := wheelUpsilonUpperBlock_step b27 h1212
    have b29 : wheelUpsilonUpperBlock 100000000 1184 29 = 751104615 := wheelUpsilonUpperBlock_step b28 h1213
    have b30 : wheelUpsilonUpperBlock 100000000 1184 30 = 751104615 := wheelUpsilonUpperBlock_step b29 h1214
    have b31 : wheelUpsilonUpperBlock 100000000 1184 31 = 751104615 := wheelUpsilonUpperBlock_step b30 h1215
    have b32 : wheelUpsilonUpperBlock 100000000 1184 32 = 751104615 := wheelUpsilonUpperBlock_step b31 h1216
    exact b32
  ·
    have h1217 : wheelUpsilonUpperTerm 100000000 1217 = 100164474 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1218 : wheelUpsilonUpperTerm 100000000 1218 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1219 : wheelUpsilonUpperTerm 100000000 1219 = 113286714 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1220 : wheelUpsilonUpperTerm 100000000 1220 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1221 : wheelUpsilonUpperTerm 100000000 1221 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1222 : wheelUpsilonUpperTerm 100000000 1222 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1223 : wheelUpsilonUpperTerm 100000000 1223 = 100163667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1224 : wheelUpsilonUpperTerm 100000000 1224 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1225 : wheelUpsilonUpperTerm 100000000 1225 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1226 : wheelUpsilonUpperTerm 100000000 1226 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1227 : wheelUpsilonUpperTerm 100000000 1227 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1228 : wheelUpsilonUpperTerm 100000000 1228 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1229 : wheelUpsilonUpperTerm 100000000 1229 = 100162867 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1230 : wheelUpsilonUpperTerm 100000000 1230 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1231 : wheelUpsilonUpperTerm 100000000 1231 = 100162602 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1231] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1232 : wheelUpsilonUpperTerm 100000000 1232 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1233 : wheelUpsilonUpperTerm 100000000 1233 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1234 : wheelUpsilonUpperTerm 100000000 1234 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1235 : wheelUpsilonUpperTerm 100000000 1235 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1236 : wheelUpsilonUpperTerm 100000000 1236 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1237 : wheelUpsilonUpperTerm 100000000 1237 = 100161813 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1238 : wheelUpsilonUpperTerm 100000000 1238 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1239 : wheelUpsilonUpperTerm 100000000 1239 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1240 : wheelUpsilonUpperTerm 100000000 1240 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1241 : wheelUpsilonUpperTerm 100000000 1241 = 115625001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1242 : wheelUpsilonUpperTerm 100000000 1242 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1243 : wheelUpsilonUpperTerm 100000000 1243 = 122142858 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1244 : wheelUpsilonUpperTerm 100000000 1244 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1245 : wheelUpsilonUpperTerm 100000000 1245 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1246 : wheelUpsilonUpperTerm 100000000 1246 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1247 : wheelUpsilonUpperTerm 100000000 1247 = 112244898 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1248 : wheelUpsilonUpperTerm 100000000 1248 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1216 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1216 1 = 100164474 := wheelUpsilonUpperBlock_step b0 h1217
    have b2 : wheelUpsilonUpperBlock 100000000 1216 2 = 100164474 := wheelUpsilonUpperBlock_step b1 h1218
    have b3 : wheelUpsilonUpperBlock 100000000 1216 3 = 213451188 := wheelUpsilonUpperBlock_step b2 h1219
    have b4 : wheelUpsilonUpperBlock 100000000 1216 4 = 213451188 := wheelUpsilonUpperBlock_step b3 h1220
    have b5 : wheelUpsilonUpperBlock 100000000 1216 5 = 213451188 := wheelUpsilonUpperBlock_step b4 h1221
    have b6 : wheelUpsilonUpperBlock 100000000 1216 6 = 213451188 := wheelUpsilonUpperBlock_step b5 h1222
    have b7 : wheelUpsilonUpperBlock 100000000 1216 7 = 313614855 := wheelUpsilonUpperBlock_step b6 h1223
    have b8 : wheelUpsilonUpperBlock 100000000 1216 8 = 313614855 := wheelUpsilonUpperBlock_step b7 h1224
    have b9 : wheelUpsilonUpperBlock 100000000 1216 9 = 313614855 := wheelUpsilonUpperBlock_step b8 h1225
    have b10 : wheelUpsilonUpperBlock 100000000 1216 10 = 313614855 := wheelUpsilonUpperBlock_step b9 h1226
    have b11 : wheelUpsilonUpperBlock 100000000 1216 11 = 313614855 := wheelUpsilonUpperBlock_step b10 h1227
    have b12 : wheelUpsilonUpperBlock 100000000 1216 12 = 313614855 := wheelUpsilonUpperBlock_step b11 h1228
    have b13 : wheelUpsilonUpperBlock 100000000 1216 13 = 413777722 := wheelUpsilonUpperBlock_step b12 h1229
    have b14 : wheelUpsilonUpperBlock 100000000 1216 14 = 413777722 := wheelUpsilonUpperBlock_step b13 h1230
    have b15 : wheelUpsilonUpperBlock 100000000 1216 15 = 513940324 := wheelUpsilonUpperBlock_step b14 h1231
    have b16 : wheelUpsilonUpperBlock 100000000 1216 16 = 513940324 := wheelUpsilonUpperBlock_step b15 h1232
    have b17 : wheelUpsilonUpperBlock 100000000 1216 17 = 513940324 := wheelUpsilonUpperBlock_step b16 h1233
    have b18 : wheelUpsilonUpperBlock 100000000 1216 18 = 513940324 := wheelUpsilonUpperBlock_step b17 h1234
    have b19 : wheelUpsilonUpperBlock 100000000 1216 19 = 513940324 := wheelUpsilonUpperBlock_step b18 h1235
    have b20 : wheelUpsilonUpperBlock 100000000 1216 20 = 513940324 := wheelUpsilonUpperBlock_step b19 h1236
    have b21 : wheelUpsilonUpperBlock 100000000 1216 21 = 614102137 := wheelUpsilonUpperBlock_step b20 h1237
    have b22 : wheelUpsilonUpperBlock 100000000 1216 22 = 614102137 := wheelUpsilonUpperBlock_step b21 h1238
    have b23 : wheelUpsilonUpperBlock 100000000 1216 23 = 614102137 := wheelUpsilonUpperBlock_step b22 h1239
    have b24 : wheelUpsilonUpperBlock 100000000 1216 24 = 614102137 := wheelUpsilonUpperBlock_step b23 h1240
    have b25 : wheelUpsilonUpperBlock 100000000 1216 25 = 729727138 := wheelUpsilonUpperBlock_step b24 h1241
    have b26 : wheelUpsilonUpperBlock 100000000 1216 26 = 729727138 := wheelUpsilonUpperBlock_step b25 h1242
    have b27 : wheelUpsilonUpperBlock 100000000 1216 27 = 851869996 := wheelUpsilonUpperBlock_step b26 h1243
    have b28 : wheelUpsilonUpperBlock 100000000 1216 28 = 851869996 := wheelUpsilonUpperBlock_step b27 h1244
    have b29 : wheelUpsilonUpperBlock 100000000 1216 29 = 851869996 := wheelUpsilonUpperBlock_step b28 h1245
    have b30 : wheelUpsilonUpperBlock 100000000 1216 30 = 851869996 := wheelUpsilonUpperBlock_step b29 h1246
    have b31 : wheelUpsilonUpperBlock 100000000 1216 31 = 964114894 := wheelUpsilonUpperBlock_step b30 h1247
    have b32 : wheelUpsilonUpperBlock 100000000 1216 32 = 964114894 := wheelUpsilonUpperBlock_step b31 h1248
    exact b32
  ·
    have h1249 : wheelUpsilonUpperTerm 100000000 1249 = 100160257 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1249] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1250 : wheelUpsilonUpperTerm 100000000 1250 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1251 : wheelUpsilonUpperTerm 100000000 1251 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1252 : wheelUpsilonUpperTerm 100000000 1252 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1253 : wheelUpsilonUpperTerm 100000000 1253 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1254 : wheelUpsilonUpperTerm 100000000 1254 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1255 : wheelUpsilonUpperTerm 100000000 1255 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1256 : wheelUpsilonUpperTerm 100000000 1256 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1257 : wheelUpsilonUpperTerm 100000000 1257 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1258 : wheelUpsilonUpperTerm 100000000 1258 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1259 : wheelUpsilonUpperTerm 100000000 1259 = 100158983 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1259] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1260 : wheelUpsilonUpperTerm 100000000 1260 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1261 : wheelUpsilonUpperTerm 100000000 1261 = 119097223 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1262 : wheelUpsilonUpperTerm 100000000 1262 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1263 : wheelUpsilonUpperTerm 100000000 1263 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1264 : wheelUpsilonUpperTerm 100000000 1264 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1265 : wheelUpsilonUpperTerm 100000000 1265 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1266 : wheelUpsilonUpperTerm 100000000 1266 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1267 : wheelUpsilonUpperTerm 100000000 1267 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1268 : wheelUpsilonUpperTerm 100000000 1268 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1269 : wheelUpsilonUpperTerm 100000000 1269 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1270 : wheelUpsilonUpperTerm 100000000 1270 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1271 : wheelUpsilonUpperTerm 100000000 1271 = 112000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1272 : wheelUpsilonUpperTerm 100000000 1272 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1273 : wheelUpsilonUpperTerm 100000000 1273 = 114478115 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1274 : wheelUpsilonUpperTerm 100000000 1274 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1275 : wheelUpsilonUpperTerm 100000000 1275 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1276 : wheelUpsilonUpperTerm 100000000 1276 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1277 : wheelUpsilonUpperTerm 100000000 1277 = 100156740 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1278 : wheelUpsilonUpperTerm 100000000 1278 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1279 : wheelUpsilonUpperTerm 100000000 1279 = 100156495 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1279] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1280 : wheelUpsilonUpperTerm 100000000 1280 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1248 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1248 1 = 100160257 := wheelUpsilonUpperBlock_step b0 h1249
    have b2 : wheelUpsilonUpperBlock 100000000 1248 2 = 100160257 := wheelUpsilonUpperBlock_step b1 h1250
    have b3 : wheelUpsilonUpperBlock 100000000 1248 3 = 100160257 := wheelUpsilonUpperBlock_step b2 h1251
    have b4 : wheelUpsilonUpperBlock 100000000 1248 4 = 100160257 := wheelUpsilonUpperBlock_step b3 h1252
    have b5 : wheelUpsilonUpperBlock 100000000 1248 5 = 100160257 := wheelUpsilonUpperBlock_step b4 h1253
    have b6 : wheelUpsilonUpperBlock 100000000 1248 6 = 100160257 := wheelUpsilonUpperBlock_step b5 h1254
    have b7 : wheelUpsilonUpperBlock 100000000 1248 7 = 100160257 := wheelUpsilonUpperBlock_step b6 h1255
    have b8 : wheelUpsilonUpperBlock 100000000 1248 8 = 100160257 := wheelUpsilonUpperBlock_step b7 h1256
    have b9 : wheelUpsilonUpperBlock 100000000 1248 9 = 100160257 := wheelUpsilonUpperBlock_step b8 h1257
    have b10 : wheelUpsilonUpperBlock 100000000 1248 10 = 100160257 := wheelUpsilonUpperBlock_step b9 h1258
    have b11 : wheelUpsilonUpperBlock 100000000 1248 11 = 200319240 := wheelUpsilonUpperBlock_step b10 h1259
    have b12 : wheelUpsilonUpperBlock 100000000 1248 12 = 200319240 := wheelUpsilonUpperBlock_step b11 h1260
    have b13 : wheelUpsilonUpperBlock 100000000 1248 13 = 319416463 := wheelUpsilonUpperBlock_step b12 h1261
    have b14 : wheelUpsilonUpperBlock 100000000 1248 14 = 319416463 := wheelUpsilonUpperBlock_step b13 h1262
    have b15 : wheelUpsilonUpperBlock 100000000 1248 15 = 319416463 := wheelUpsilonUpperBlock_step b14 h1263
    have b16 : wheelUpsilonUpperBlock 100000000 1248 16 = 319416463 := wheelUpsilonUpperBlock_step b15 h1264
    have b17 : wheelUpsilonUpperBlock 100000000 1248 17 = 319416463 := wheelUpsilonUpperBlock_step b16 h1265
    have b18 : wheelUpsilonUpperBlock 100000000 1248 18 = 319416463 := wheelUpsilonUpperBlock_step b17 h1266
    have b19 : wheelUpsilonUpperBlock 100000000 1248 19 = 319416463 := wheelUpsilonUpperBlock_step b18 h1267
    have b20 : wheelUpsilonUpperBlock 100000000 1248 20 = 319416463 := wheelUpsilonUpperBlock_step b19 h1268
    have b21 : wheelUpsilonUpperBlock 100000000 1248 21 = 319416463 := wheelUpsilonUpperBlock_step b20 h1269
    have b22 : wheelUpsilonUpperBlock 100000000 1248 22 = 319416463 := wheelUpsilonUpperBlock_step b21 h1270
    have b23 : wheelUpsilonUpperBlock 100000000 1248 23 = 431416464 := wheelUpsilonUpperBlock_step b22 h1271
    have b24 : wheelUpsilonUpperBlock 100000000 1248 24 = 431416464 := wheelUpsilonUpperBlock_step b23 h1272
    have b25 : wheelUpsilonUpperBlock 100000000 1248 25 = 545894579 := wheelUpsilonUpperBlock_step b24 h1273
    have b26 : wheelUpsilonUpperBlock 100000000 1248 26 = 545894579 := wheelUpsilonUpperBlock_step b25 h1274
    have b27 : wheelUpsilonUpperBlock 100000000 1248 27 = 545894579 := wheelUpsilonUpperBlock_step b26 h1275
    have b28 : wheelUpsilonUpperBlock 100000000 1248 28 = 545894579 := wheelUpsilonUpperBlock_step b27 h1276
    have b29 : wheelUpsilonUpperBlock 100000000 1248 29 = 646051319 := wheelUpsilonUpperBlock_step b28 h1277
    have b30 : wheelUpsilonUpperBlock 100000000 1248 30 = 646051319 := wheelUpsilonUpperBlock_step b29 h1278
    have b31 : wheelUpsilonUpperBlock 100000000 1248 31 = 746207814 := wheelUpsilonUpperBlock_step b30 h1279
    have b32 : wheelUpsilonUpperBlock 100000000 1248 32 = 746207814 := wheelUpsilonUpperBlock_step b31 h1280
    exact b32
  ·
    have h1281 : wheelUpsilonUpperTerm 100000000 1281 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1282 : wheelUpsilonUpperTerm 100000000 1282 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1283 : wheelUpsilonUpperTerm 100000000 1283 = 100156007 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1284 : wheelUpsilonUpperTerm 100000000 1284 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1285 : wheelUpsilonUpperTerm 100000000 1285 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1286 : wheelUpsilonUpperTerm 100000000 1286 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1287 : wheelUpsilonUpperTerm 100000000 1287 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1288 : wheelUpsilonUpperTerm 100000000 1288 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1289 : wheelUpsilonUpperTerm 100000000 1289 = 100155280 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1289] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1290 : wheelUpsilonUpperTerm 100000000 1290 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1291 : wheelUpsilonUpperTerm 100000000 1291 = 100155039 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1291] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1292 : wheelUpsilonUpperTerm 100000000 1292 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1293 : wheelUpsilonUpperTerm 100000000 1293 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1294 : wheelUpsilonUpperTerm 100000000 1294 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1295 : wheelUpsilonUpperTerm 100000000 1295 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1296 : wheelUpsilonUpperTerm 100000000 1296 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1297 : wheelUpsilonUpperTerm 100000000 1297 = 100154321 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1298 : wheelUpsilonUpperTerm 100000000 1298 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1299 : wheelUpsilonUpperTerm 100000000 1299 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1300 : wheelUpsilonUpperTerm 100000000 1300 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1301 : wheelUpsilonUpperTerm 100000000 1301 = 100153847 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1301] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1302 : wheelUpsilonUpperTerm 100000000 1302 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1303 : wheelUpsilonUpperTerm 100000000 1303 = 100153610 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1303] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1304 : wheelUpsilonUpperTerm 100000000 1304 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1305 : wheelUpsilonUpperTerm 100000000 1305 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1306 : wheelUpsilonUpperTerm 100000000 1306 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1307 : wheelUpsilonUpperTerm 100000000 1307 = 100153140 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1308 : wheelUpsilonUpperTerm 100000000 1308 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1309 : wheelUpsilonUpperTerm 100000000 1309 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1310 : wheelUpsilonUpperTerm 100000000 1310 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1311 : wheelUpsilonUpperTerm 100000000 1311 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1312 : wheelUpsilonUpperTerm 100000000 1312 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1280 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1280 1 = 0 := wheelUpsilonUpperBlock_step b0 h1281
    have b2 : wheelUpsilonUpperBlock 100000000 1280 2 = 0 := wheelUpsilonUpperBlock_step b1 h1282
    have b3 : wheelUpsilonUpperBlock 100000000 1280 3 = 100156007 := wheelUpsilonUpperBlock_step b2 h1283
    have b4 : wheelUpsilonUpperBlock 100000000 1280 4 = 100156007 := wheelUpsilonUpperBlock_step b3 h1284
    have b5 : wheelUpsilonUpperBlock 100000000 1280 5 = 100156007 := wheelUpsilonUpperBlock_step b4 h1285
    have b6 : wheelUpsilonUpperBlock 100000000 1280 6 = 100156007 := wheelUpsilonUpperBlock_step b5 h1286
    have b7 : wheelUpsilonUpperBlock 100000000 1280 7 = 100156007 := wheelUpsilonUpperBlock_step b6 h1287
    have b8 : wheelUpsilonUpperBlock 100000000 1280 8 = 100156007 := wheelUpsilonUpperBlock_step b7 h1288
    have b9 : wheelUpsilonUpperBlock 100000000 1280 9 = 200311287 := wheelUpsilonUpperBlock_step b8 h1289
    have b10 : wheelUpsilonUpperBlock 100000000 1280 10 = 200311287 := wheelUpsilonUpperBlock_step b9 h1290
    have b11 : wheelUpsilonUpperBlock 100000000 1280 11 = 300466326 := wheelUpsilonUpperBlock_step b10 h1291
    have b12 : wheelUpsilonUpperBlock 100000000 1280 12 = 300466326 := wheelUpsilonUpperBlock_step b11 h1292
    have b13 : wheelUpsilonUpperBlock 100000000 1280 13 = 300466326 := wheelUpsilonUpperBlock_step b12 h1293
    have b14 : wheelUpsilonUpperBlock 100000000 1280 14 = 300466326 := wheelUpsilonUpperBlock_step b13 h1294
    have b15 : wheelUpsilonUpperBlock 100000000 1280 15 = 300466326 := wheelUpsilonUpperBlock_step b14 h1295
    have b16 : wheelUpsilonUpperBlock 100000000 1280 16 = 300466326 := wheelUpsilonUpperBlock_step b15 h1296
    have b17 : wheelUpsilonUpperBlock 100000000 1280 17 = 400620647 := wheelUpsilonUpperBlock_step b16 h1297
    have b18 : wheelUpsilonUpperBlock 100000000 1280 18 = 400620647 := wheelUpsilonUpperBlock_step b17 h1298
    have b19 : wheelUpsilonUpperBlock 100000000 1280 19 = 400620647 := wheelUpsilonUpperBlock_step b18 h1299
    have b20 : wheelUpsilonUpperBlock 100000000 1280 20 = 400620647 := wheelUpsilonUpperBlock_step b19 h1300
    have b21 : wheelUpsilonUpperBlock 100000000 1280 21 = 500774494 := wheelUpsilonUpperBlock_step b20 h1301
    have b22 : wheelUpsilonUpperBlock 100000000 1280 22 = 500774494 := wheelUpsilonUpperBlock_step b21 h1302
    have b23 : wheelUpsilonUpperBlock 100000000 1280 23 = 600928104 := wheelUpsilonUpperBlock_step b22 h1303
    have b24 : wheelUpsilonUpperBlock 100000000 1280 24 = 600928104 := wheelUpsilonUpperBlock_step b23 h1304
    have b25 : wheelUpsilonUpperBlock 100000000 1280 25 = 600928104 := wheelUpsilonUpperBlock_step b24 h1305
    have b26 : wheelUpsilonUpperBlock 100000000 1280 26 = 600928104 := wheelUpsilonUpperBlock_step b25 h1306
    have b27 : wheelUpsilonUpperBlock 100000000 1280 27 = 701081244 := wheelUpsilonUpperBlock_step b26 h1307
    have b28 : wheelUpsilonUpperBlock 100000000 1280 28 = 701081244 := wheelUpsilonUpperBlock_step b27 h1308
    have b29 : wheelUpsilonUpperBlock 100000000 1280 29 = 701081244 := wheelUpsilonUpperBlock_step b28 h1309
    have b30 : wheelUpsilonUpperBlock 100000000 1280 30 = 701081244 := wheelUpsilonUpperBlock_step b29 h1310
    have b31 : wheelUpsilonUpperBlock 100000000 1280 31 = 701081244 := wheelUpsilonUpperBlock_step b30 h1311
    have b32 : wheelUpsilonUpperBlock 100000000 1280 32 = 701081244 := wheelUpsilonUpperBlock_step b31 h1312
    exact b32
  ·
    have h1313 : wheelUpsilonUpperTerm 100000000 1313 = 119000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1314 : wheelUpsilonUpperTerm 100000000 1314 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1315 : wheelUpsilonUpperTerm 100000000 1315 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1316 : wheelUpsilonUpperTerm 100000000 1316 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1317 : wheelUpsilonUpperTerm 100000000 1317 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1318 : wheelUpsilonUpperTerm 100000000 1318 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1319 : wheelUpsilonUpperTerm 100000000 1319 = 100151746 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1319] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1320 : wheelUpsilonUpperTerm 100000000 1320 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1312 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1312 1 = 119000001 := wheelUpsilonUpperBlock_step b0 h1313
    have b2 : wheelUpsilonUpperBlock 100000000 1312 2 = 119000001 := wheelUpsilonUpperBlock_step b1 h1314
    have b3 : wheelUpsilonUpperBlock 100000000 1312 3 = 119000001 := wheelUpsilonUpperBlock_step b2 h1315
    have b4 : wheelUpsilonUpperBlock 100000000 1312 4 = 119000001 := wheelUpsilonUpperBlock_step b3 h1316
    have b5 : wheelUpsilonUpperBlock 100000000 1312 5 = 119000001 := wheelUpsilonUpperBlock_step b4 h1317
    have b6 : wheelUpsilonUpperBlock 100000000 1312 6 = 119000001 := wheelUpsilonUpperBlock_step b5 h1318
    have b7 : wheelUpsilonUpperBlock 100000000 1312 7 = 219151747 := wheelUpsilonUpperBlock_step b6 h1319
    have b8 : wheelUpsilonUpperBlock 100000000 1312 8 = 219151747 := wheelUpsilonUpperBlock_step b7 h1320
    exact b8
  ·
    have h1321 : wheelUpsilonUpperTerm 100000000 1321 = 100151516 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1321] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1322 : wheelUpsilonUpperTerm 100000000 1322 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1323 : wheelUpsilonUpperTerm 100000000 1323 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1324 : wheelUpsilonUpperTerm 100000000 1324 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1325 : wheelUpsilonUpperTerm 100000000 1325 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1326 : wheelUpsilonUpperTerm 100000000 1326 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1327 : wheelUpsilonUpperTerm 100000000 1327 = 100150830 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1327] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1328 : wheelUpsilonUpperTerm 100000000 1328 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1329 : wheelUpsilonUpperTerm 100000000 1329 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1330 : wheelUpsilonUpperTerm 100000000 1330 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1331 : wheelUpsilonUpperTerm 100000000 1331 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1332 : wheelUpsilonUpperTerm 100000000 1332 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1333 : wheelUpsilonUpperTerm 100000000 1333 = 111746032 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1334 : wheelUpsilonUpperTerm 100000000 1334 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1335 : wheelUpsilonUpperTerm 100000000 1335 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1336 : wheelUpsilonUpperTerm 100000000 1336 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1337 : wheelUpsilonUpperTerm 100000000 1337 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1338 : wheelUpsilonUpperTerm 100000000 1338 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1339 : wheelUpsilonUpperTerm 100000000 1339 = 118954249 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1340 : wheelUpsilonUpperTerm 100000000 1340 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1341 : wheelUpsilonUpperTerm 100000000 1341 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1342 : wheelUpsilonUpperTerm 100000000 1342 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1343 : wheelUpsilonUpperTerm 100000000 1343 = 115384616 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1344 : wheelUpsilonUpperTerm 100000000 1344 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1320 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1320 1 = 100151516 := wheelUpsilonUpperBlock_step b0 h1321
    have b2 : wheelUpsilonUpperBlock 100000000 1320 2 = 100151516 := wheelUpsilonUpperBlock_step b1 h1322
    have b3 : wheelUpsilonUpperBlock 100000000 1320 3 = 100151516 := wheelUpsilonUpperBlock_step b2 h1323
    have b4 : wheelUpsilonUpperBlock 100000000 1320 4 = 100151516 := wheelUpsilonUpperBlock_step b3 h1324
    have b5 : wheelUpsilonUpperBlock 100000000 1320 5 = 100151516 := wheelUpsilonUpperBlock_step b4 h1325
    have b6 : wheelUpsilonUpperBlock 100000000 1320 6 = 100151516 := wheelUpsilonUpperBlock_step b5 h1326
    have b7 : wheelUpsilonUpperBlock 100000000 1320 7 = 200302346 := wheelUpsilonUpperBlock_step b6 h1327
    have b8 : wheelUpsilonUpperBlock 100000000 1320 8 = 200302346 := wheelUpsilonUpperBlock_step b7 h1328
    have b9 : wheelUpsilonUpperBlock 100000000 1320 9 = 200302346 := wheelUpsilonUpperBlock_step b8 h1329
    have b10 : wheelUpsilonUpperBlock 100000000 1320 10 = 200302346 := wheelUpsilonUpperBlock_step b9 h1330
    have b11 : wheelUpsilonUpperBlock 100000000 1320 11 = 200302346 := wheelUpsilonUpperBlock_step b10 h1331
    have b12 : wheelUpsilonUpperBlock 100000000 1320 12 = 200302346 := wheelUpsilonUpperBlock_step b11 h1332
    have b13 : wheelUpsilonUpperBlock 100000000 1320 13 = 312048378 := wheelUpsilonUpperBlock_step b12 h1333
    have b14 : wheelUpsilonUpperBlock 100000000 1320 14 = 312048378 := wheelUpsilonUpperBlock_step b13 h1334
    have b15 : wheelUpsilonUpperBlock 100000000 1320 15 = 312048378 := wheelUpsilonUpperBlock_step b14 h1335
    have b16 : wheelUpsilonUpperBlock 100000000 1320 16 = 312048378 := wheelUpsilonUpperBlock_step b15 h1336
    have b17 : wheelUpsilonUpperBlock 100000000 1320 17 = 312048378 := wheelUpsilonUpperBlock_step b16 h1337
    have b18 : wheelUpsilonUpperBlock 100000000 1320 18 = 312048378 := wheelUpsilonUpperBlock_step b17 h1338
    have b19 : wheelUpsilonUpperBlock 100000000 1320 19 = 431002627 := wheelUpsilonUpperBlock_step b18 h1339
    have b20 : wheelUpsilonUpperBlock 100000000 1320 20 = 431002627 := wheelUpsilonUpperBlock_step b19 h1340
    have b21 : wheelUpsilonUpperBlock 100000000 1320 21 = 431002627 := wheelUpsilonUpperBlock_step b20 h1341
    have b22 : wheelUpsilonUpperBlock 100000000 1320 22 = 431002627 := wheelUpsilonUpperBlock_step b21 h1342
    have b23 : wheelUpsilonUpperBlock 100000000 1320 23 = 546387243 := wheelUpsilonUpperBlock_step b22 h1343
    have b24 : wheelUpsilonUpperBlock 100000000 1320 24 = 546387243 := wheelUpsilonUpperBlock_step b23 h1344
    exact b24

end Subcubic.Wheel210.UpsilonFinite
