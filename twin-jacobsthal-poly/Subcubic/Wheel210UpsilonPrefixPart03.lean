import Subcubic.Wheel210UpsilonPrefixPart01

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_03 :
    wheelUpsilonUpperBlock 100000000 128 14 = 304458327 ∧
    wheelUpsilonUpperBlock 100000000 142 18 = 443966739 ∧
    wheelUpsilonUpperBlock 100000000 160 26 = 505836887 ∧
    wheelUpsilonUpperBlock 100000000 186 6 = 236052633 ∧
    wheelUpsilonUpperBlock 100000000 192 32 = 769508795 ∧
    wheelUpsilonUpperBlock 100000000 224 16 = 403464555 ∧
    wheelUpsilonUpperBlock 100000000 240 16 = 462172056 ∧
    wheelUpsilonUpperBlock 100000000 256 32 = 705179764 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h129 : wheelUpsilonUpperTerm 100000000 129 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h130 : wheelUpsilonUpperTerm 100000000 130 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h131 : wheelUpsilonUpperTerm 100000000 131 = 101538462 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h132 : wheelUpsilonUpperTerm 100000000 132 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h133 : wheelUpsilonUpperTerm 100000000 133 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h134 : wheelUpsilonUpperTerm 100000000 134 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h135 : wheelUpsilonUpperTerm 100000000 135 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h136 : wheelUpsilonUpperTerm 100000000 136 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h137 : wheelUpsilonUpperTerm 100000000 137 = 101470589 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h138 : wheelUpsilonUpperTerm 100000000 138 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h139 : wheelUpsilonUpperTerm 100000000 139 = 101449276 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h140 : wheelUpsilonUpperTerm 100000000 140 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h141 : wheelUpsilonUpperTerm 100000000 141 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h142 : wheelUpsilonUpperTerm 100000000 142 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 128 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 128 1 = 0 := wheelUpsilonUpperBlock_step b0 h129
    have b2 : wheelUpsilonUpperBlock 100000000 128 2 = 0 := wheelUpsilonUpperBlock_step b1 h130
    have b3 : wheelUpsilonUpperBlock 100000000 128 3 = 101538462 := wheelUpsilonUpperBlock_step b2 h131
    have b4 : wheelUpsilonUpperBlock 100000000 128 4 = 101538462 := wheelUpsilonUpperBlock_step b3 h132
    have b5 : wheelUpsilonUpperBlock 100000000 128 5 = 101538462 := wheelUpsilonUpperBlock_step b4 h133
    have b6 : wheelUpsilonUpperBlock 100000000 128 6 = 101538462 := wheelUpsilonUpperBlock_step b5 h134
    have b7 : wheelUpsilonUpperBlock 100000000 128 7 = 101538462 := wheelUpsilonUpperBlock_step b6 h135
    have b8 : wheelUpsilonUpperBlock 100000000 128 8 = 101538462 := wheelUpsilonUpperBlock_step b7 h136
    have b9 : wheelUpsilonUpperBlock 100000000 128 9 = 203009051 := wheelUpsilonUpperBlock_step b8 h137
    have b10 : wheelUpsilonUpperBlock 100000000 128 10 = 203009051 := wheelUpsilonUpperBlock_step b9 h138
    have b11 : wheelUpsilonUpperBlock 100000000 128 11 = 304458327 := wheelUpsilonUpperBlock_step b10 h139
    have b12 : wheelUpsilonUpperBlock 100000000 128 12 = 304458327 := wheelUpsilonUpperBlock_step b11 h140
    have b13 : wheelUpsilonUpperBlock 100000000 128 13 = 304458327 := wheelUpsilonUpperBlock_step b12 h141
    have b14 : wheelUpsilonUpperBlock 100000000 128 14 = 304458327 := wheelUpsilonUpperBlock_step b13 h142
    exact b14
  ·
    have h143 : wheelUpsilonUpperTerm 100000000 143 = 140000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h144 : wheelUpsilonUpperTerm 100000000 144 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h145 : wheelUpsilonUpperTerm 100000000 145 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h146 : wheelUpsilonUpperTerm 100000000 146 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h147 : wheelUpsilonUpperTerm 100000000 147 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h148 : wheelUpsilonUpperTerm 100000000 148 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h149 : wheelUpsilonUpperTerm 100000000 149 = 101351352 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h150 : wheelUpsilonUpperTerm 100000000 150 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h151 : wheelUpsilonUpperTerm 100000000 151 = 101333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h152 : wheelUpsilonUpperTerm 100000000 152 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h153 : wheelUpsilonUpperTerm 100000000 153 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h154 : wheelUpsilonUpperTerm 100000000 154 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h155 : wheelUpsilonUpperTerm 100000000 155 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h156 : wheelUpsilonUpperTerm 100000000 156 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h157 : wheelUpsilonUpperTerm 100000000 157 = 101282052 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h158 : wheelUpsilonUpperTerm 100000000 158 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h159 : wheelUpsilonUpperTerm 100000000 159 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h160 : wheelUpsilonUpperTerm 100000000 160 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 142 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 142 1 = 140000001 := wheelUpsilonUpperBlock_step b0 h143
    have b2 : wheelUpsilonUpperBlock 100000000 142 2 = 140000001 := wheelUpsilonUpperBlock_step b1 h144
    have b3 : wheelUpsilonUpperBlock 100000000 142 3 = 140000001 := wheelUpsilonUpperBlock_step b2 h145
    have b4 : wheelUpsilonUpperBlock 100000000 142 4 = 140000001 := wheelUpsilonUpperBlock_step b3 h146
    have b5 : wheelUpsilonUpperBlock 100000000 142 5 = 140000001 := wheelUpsilonUpperBlock_step b4 h147
    have b6 : wheelUpsilonUpperBlock 100000000 142 6 = 140000001 := wheelUpsilonUpperBlock_step b5 h148
    have b7 : wheelUpsilonUpperBlock 100000000 142 7 = 241351353 := wheelUpsilonUpperBlock_step b6 h149
    have b8 : wheelUpsilonUpperBlock 100000000 142 8 = 241351353 := wheelUpsilonUpperBlock_step b7 h150
    have b9 : wheelUpsilonUpperBlock 100000000 142 9 = 342684687 := wheelUpsilonUpperBlock_step b8 h151
    have b10 : wheelUpsilonUpperBlock 100000000 142 10 = 342684687 := wheelUpsilonUpperBlock_step b9 h152
    have b11 : wheelUpsilonUpperBlock 100000000 142 11 = 342684687 := wheelUpsilonUpperBlock_step b10 h153
    have b12 : wheelUpsilonUpperBlock 100000000 142 12 = 342684687 := wheelUpsilonUpperBlock_step b11 h154
    have b13 : wheelUpsilonUpperBlock 100000000 142 13 = 342684687 := wheelUpsilonUpperBlock_step b12 h155
    have b14 : wheelUpsilonUpperBlock 100000000 142 14 = 342684687 := wheelUpsilonUpperBlock_step b13 h156
    have b15 : wheelUpsilonUpperBlock 100000000 142 15 = 443966739 := wheelUpsilonUpperBlock_step b14 h157
    have b16 : wheelUpsilonUpperBlock 100000000 142 16 = 443966739 := wheelUpsilonUpperBlock_step b15 h158
    have b17 : wheelUpsilonUpperBlock 100000000 142 17 = 443966739 := wheelUpsilonUpperBlock_step b16 h159
    have b18 : wheelUpsilonUpperBlock 100000000 142 18 = 443966739 := wheelUpsilonUpperBlock_step b17 h160
    exact b18
  ·
    have h161 : wheelUpsilonUpperTerm 100000000 161 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h162 : wheelUpsilonUpperTerm 100000000 162 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h163 : wheelUpsilonUpperTerm 100000000 163 = 101234568 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h164 : wheelUpsilonUpperTerm 100000000 164 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h165 : wheelUpsilonUpperTerm 100000000 165 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h166 : wheelUpsilonUpperTerm 100000000 166 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h167 : wheelUpsilonUpperTerm 100000000 167 = 101204820 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h168 : wheelUpsilonUpperTerm 100000000 168 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h169 : wheelUpsilonUpperTerm 100000000 169 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h170 : wheelUpsilonUpperTerm 100000000 170 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h171 : wheelUpsilonUpperTerm 100000000 171 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h172 : wheelUpsilonUpperTerm 100000000 172 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h173 : wheelUpsilonUpperTerm 100000000 173 = 101162791 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h174 : wheelUpsilonUpperTerm 100000000 174 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h175 : wheelUpsilonUpperTerm 100000000 175 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h176 : wheelUpsilonUpperTerm 100000000 176 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h177 : wheelUpsilonUpperTerm 100000000 177 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h178 : wheelUpsilonUpperTerm 100000000 178 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h179 : wheelUpsilonUpperTerm 100000000 179 = 101123596 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h180 : wheelUpsilonUpperTerm 100000000 180 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h181 : wheelUpsilonUpperTerm 100000000 181 = 101111112 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h182 : wheelUpsilonUpperTerm 100000000 182 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h183 : wheelUpsilonUpperTerm 100000000 183 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h184 : wheelUpsilonUpperTerm 100000000 184 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h185 : wheelUpsilonUpperTerm 100000000 185 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h186 : wheelUpsilonUpperTerm 100000000 186 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 160 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 160 1 = 0 := wheelUpsilonUpperBlock_step b0 h161
    have b2 : wheelUpsilonUpperBlock 100000000 160 2 = 0 := wheelUpsilonUpperBlock_step b1 h162
    have b3 : wheelUpsilonUpperBlock 100000000 160 3 = 101234568 := wheelUpsilonUpperBlock_step b2 h163
    have b4 : wheelUpsilonUpperBlock 100000000 160 4 = 101234568 := wheelUpsilonUpperBlock_step b3 h164
    have b5 : wheelUpsilonUpperBlock 100000000 160 5 = 101234568 := wheelUpsilonUpperBlock_step b4 h165
    have b6 : wheelUpsilonUpperBlock 100000000 160 6 = 101234568 := wheelUpsilonUpperBlock_step b5 h166
    have b7 : wheelUpsilonUpperBlock 100000000 160 7 = 202439388 := wheelUpsilonUpperBlock_step b6 h167
    have b8 : wheelUpsilonUpperBlock 100000000 160 8 = 202439388 := wheelUpsilonUpperBlock_step b7 h168
    have b9 : wheelUpsilonUpperBlock 100000000 160 9 = 202439388 := wheelUpsilonUpperBlock_step b8 h169
    have b10 : wheelUpsilonUpperBlock 100000000 160 10 = 202439388 := wheelUpsilonUpperBlock_step b9 h170
    have b11 : wheelUpsilonUpperBlock 100000000 160 11 = 202439388 := wheelUpsilonUpperBlock_step b10 h171
    have b12 : wheelUpsilonUpperBlock 100000000 160 12 = 202439388 := wheelUpsilonUpperBlock_step b11 h172
    have b13 : wheelUpsilonUpperBlock 100000000 160 13 = 303602179 := wheelUpsilonUpperBlock_step b12 h173
    have b14 : wheelUpsilonUpperBlock 100000000 160 14 = 303602179 := wheelUpsilonUpperBlock_step b13 h174
    have b15 : wheelUpsilonUpperBlock 100000000 160 15 = 303602179 := wheelUpsilonUpperBlock_step b14 h175
    have b16 : wheelUpsilonUpperBlock 100000000 160 16 = 303602179 := wheelUpsilonUpperBlock_step b15 h176
    have b17 : wheelUpsilonUpperBlock 100000000 160 17 = 303602179 := wheelUpsilonUpperBlock_step b16 h177
    have b18 : wheelUpsilonUpperBlock 100000000 160 18 = 303602179 := wheelUpsilonUpperBlock_step b17 h178
    have b19 : wheelUpsilonUpperBlock 100000000 160 19 = 404725775 := wheelUpsilonUpperBlock_step b18 h179
    have b20 : wheelUpsilonUpperBlock 100000000 160 20 = 404725775 := wheelUpsilonUpperBlock_step b19 h180
    have b21 : wheelUpsilonUpperBlock 100000000 160 21 = 505836887 := wheelUpsilonUpperBlock_step b20 h181
    have b22 : wheelUpsilonUpperBlock 100000000 160 22 = 505836887 := wheelUpsilonUpperBlock_step b21 h182
    have b23 : wheelUpsilonUpperBlock 100000000 160 23 = 505836887 := wheelUpsilonUpperBlock_step b22 h183
    have b24 : wheelUpsilonUpperBlock 100000000 160 24 = 505836887 := wheelUpsilonUpperBlock_step b23 h184
    have b25 : wheelUpsilonUpperBlock 100000000 160 25 = 505836887 := wheelUpsilonUpperBlock_step b24 h185
    have b26 : wheelUpsilonUpperBlock 100000000 160 26 = 505836887 := wheelUpsilonUpperBlock_step b25 h186
    exact b26
  ·
    have h187 : wheelUpsilonUpperTerm 100000000 187 = 135000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h188 : wheelUpsilonUpperTerm 100000000 188 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h189 : wheelUpsilonUpperTerm 100000000 189 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h190 : wheelUpsilonUpperTerm 100000000 190 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h191 : wheelUpsilonUpperTerm 100000000 191 = 101052632 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h192 : wheelUpsilonUpperTerm 100000000 192 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 186 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 186 1 = 135000001 := wheelUpsilonUpperBlock_step b0 h187
    have b2 : wheelUpsilonUpperBlock 100000000 186 2 = 135000001 := wheelUpsilonUpperBlock_step b1 h188
    have b3 : wheelUpsilonUpperBlock 100000000 186 3 = 135000001 := wheelUpsilonUpperBlock_step b2 h189
    have b4 : wheelUpsilonUpperBlock 100000000 186 4 = 135000001 := wheelUpsilonUpperBlock_step b3 h190
    have b5 : wheelUpsilonUpperBlock 100000000 186 5 = 236052633 := wheelUpsilonUpperBlock_step b4 h191
    have b6 : wheelUpsilonUpperBlock 100000000 186 6 = 236052633 := wheelUpsilonUpperBlock_step b5 h192
    exact b6
  ·
    have h193 : wheelUpsilonUpperTerm 100000000 193 = 101041667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h194 : wheelUpsilonUpperTerm 100000000 194 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h195 : wheelUpsilonUpperTerm 100000000 195 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h196 : wheelUpsilonUpperTerm 100000000 196 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h197 : wheelUpsilonUpperTerm 100000000 197 = 101020409 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h198 : wheelUpsilonUpperTerm 100000000 198 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h199 : wheelUpsilonUpperTerm 100000000 199 = 101010102 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h200 : wheelUpsilonUpperTerm 100000000 200 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h201 : wheelUpsilonUpperTerm 100000000 201 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h202 : wheelUpsilonUpperTerm 100000000 202 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h203 : wheelUpsilonUpperTerm 100000000 203 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h204 : wheelUpsilonUpperTerm 100000000 204 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h205 : wheelUpsilonUpperTerm 100000000 205 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h206 : wheelUpsilonUpperTerm 100000000 206 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h207 : wheelUpsilonUpperTerm 100000000 207 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h208 : wheelUpsilonUpperTerm 100000000 208 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h209 : wheelUpsilonUpperTerm 100000000 209 = 133333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h210 : wheelUpsilonUpperTerm 100000000 210 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h211 : wheelUpsilonUpperTerm 100000000 211 = 100952381 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h212 : wheelUpsilonUpperTerm 100000000 212 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h213 : wheelUpsilonUpperTerm 100000000 213 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h214 : wheelUpsilonUpperTerm 100000000 214 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h215 : wheelUpsilonUpperTerm 100000000 215 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h216 : wheelUpsilonUpperTerm 100000000 216 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h217 : wheelUpsilonUpperTerm 100000000 217 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h218 : wheelUpsilonUpperTerm 100000000 218 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h219 : wheelUpsilonUpperTerm 100000000 219 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h220 : wheelUpsilonUpperTerm 100000000 220 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h221 : wheelUpsilonUpperTerm 100000000 221 = 131250001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h222 : wheelUpsilonUpperTerm 100000000 222 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h223 : wheelUpsilonUpperTerm 100000000 223 = 100900901 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h224 : wheelUpsilonUpperTerm 100000000 224 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 192 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 192 1 = 101041667 := wheelUpsilonUpperBlock_step b0 h193
    have b2 : wheelUpsilonUpperBlock 100000000 192 2 = 101041667 := wheelUpsilonUpperBlock_step b1 h194
    have b3 : wheelUpsilonUpperBlock 100000000 192 3 = 101041667 := wheelUpsilonUpperBlock_step b2 h195
    have b4 : wheelUpsilonUpperBlock 100000000 192 4 = 101041667 := wheelUpsilonUpperBlock_step b3 h196
    have b5 : wheelUpsilonUpperBlock 100000000 192 5 = 202062076 := wheelUpsilonUpperBlock_step b4 h197
    have b6 : wheelUpsilonUpperBlock 100000000 192 6 = 202062076 := wheelUpsilonUpperBlock_step b5 h198
    have b7 : wheelUpsilonUpperBlock 100000000 192 7 = 303072178 := wheelUpsilonUpperBlock_step b6 h199
    have b8 : wheelUpsilonUpperBlock 100000000 192 8 = 303072178 := wheelUpsilonUpperBlock_step b7 h200
    have b9 : wheelUpsilonUpperBlock 100000000 192 9 = 303072178 := wheelUpsilonUpperBlock_step b8 h201
    have b10 : wheelUpsilonUpperBlock 100000000 192 10 = 303072178 := wheelUpsilonUpperBlock_step b9 h202
    have b11 : wheelUpsilonUpperBlock 100000000 192 11 = 303072178 := wheelUpsilonUpperBlock_step b10 h203
    have b12 : wheelUpsilonUpperBlock 100000000 192 12 = 303072178 := wheelUpsilonUpperBlock_step b11 h204
    have b13 : wheelUpsilonUpperBlock 100000000 192 13 = 303072178 := wheelUpsilonUpperBlock_step b12 h205
    have b14 : wheelUpsilonUpperBlock 100000000 192 14 = 303072178 := wheelUpsilonUpperBlock_step b13 h206
    have b15 : wheelUpsilonUpperBlock 100000000 192 15 = 303072178 := wheelUpsilonUpperBlock_step b14 h207
    have b16 : wheelUpsilonUpperBlock 100000000 192 16 = 303072178 := wheelUpsilonUpperBlock_step b15 h208
    have b17 : wheelUpsilonUpperBlock 100000000 192 17 = 436405512 := wheelUpsilonUpperBlock_step b16 h209
    have b18 : wheelUpsilonUpperBlock 100000000 192 18 = 436405512 := wheelUpsilonUpperBlock_step b17 h210
    have b19 : wheelUpsilonUpperBlock 100000000 192 19 = 537357893 := wheelUpsilonUpperBlock_step b18 h211
    have b20 : wheelUpsilonUpperBlock 100000000 192 20 = 537357893 := wheelUpsilonUpperBlock_step b19 h212
    have b21 : wheelUpsilonUpperBlock 100000000 192 21 = 537357893 := wheelUpsilonUpperBlock_step b20 h213
    have b22 : wheelUpsilonUpperBlock 100000000 192 22 = 537357893 := wheelUpsilonUpperBlock_step b21 h214
    have b23 : wheelUpsilonUpperBlock 100000000 192 23 = 537357893 := wheelUpsilonUpperBlock_step b22 h215
    have b24 : wheelUpsilonUpperBlock 100000000 192 24 = 537357893 := wheelUpsilonUpperBlock_step b23 h216
    have b25 : wheelUpsilonUpperBlock 100000000 192 25 = 537357893 := wheelUpsilonUpperBlock_step b24 h217
    have b26 : wheelUpsilonUpperBlock 100000000 192 26 = 537357893 := wheelUpsilonUpperBlock_step b25 h218
    have b27 : wheelUpsilonUpperBlock 100000000 192 27 = 537357893 := wheelUpsilonUpperBlock_step b26 h219
    have b28 : wheelUpsilonUpperBlock 100000000 192 28 = 537357893 := wheelUpsilonUpperBlock_step b27 h220
    have b29 : wheelUpsilonUpperBlock 100000000 192 29 = 668607894 := wheelUpsilonUpperBlock_step b28 h221
    have b30 : wheelUpsilonUpperBlock 100000000 192 30 = 668607894 := wheelUpsilonUpperBlock_step b29 h222
    have b31 : wheelUpsilonUpperBlock 100000000 192 31 = 769508795 := wheelUpsilonUpperBlock_step b30 h223
    have b32 : wheelUpsilonUpperBlock 100000000 192 32 = 769508795 := wheelUpsilonUpperBlock_step b31 h224
    exact b32
  ·
    have h225 : wheelUpsilonUpperTerm 100000000 225 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h226 : wheelUpsilonUpperTerm 100000000 226 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h227 : wheelUpsilonUpperTerm 100000000 227 = 100884956 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h228 : wheelUpsilonUpperTerm 100000000 228 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h229 : wheelUpsilonUpperTerm 100000000 229 = 100877193 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h230 : wheelUpsilonUpperTerm 100000000 230 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h231 : wheelUpsilonUpperTerm 100000000 231 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h232 : wheelUpsilonUpperTerm 100000000 232 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h233 : wheelUpsilonUpperTerm 100000000 233 = 100862069 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h234 : wheelUpsilonUpperTerm 100000000 234 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h235 : wheelUpsilonUpperTerm 100000000 235 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h236 : wheelUpsilonUpperTerm 100000000 236 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h237 : wheelUpsilonUpperTerm 100000000 237 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h238 : wheelUpsilonUpperTerm 100000000 238 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h239 : wheelUpsilonUpperTerm 100000000 239 = 100840337 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h240 : wheelUpsilonUpperTerm 100000000 240 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 224 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 224 1 = 0 := wheelUpsilonUpperBlock_step b0 h225
    have b2 : wheelUpsilonUpperBlock 100000000 224 2 = 0 := wheelUpsilonUpperBlock_step b1 h226
    have b3 : wheelUpsilonUpperBlock 100000000 224 3 = 100884956 := wheelUpsilonUpperBlock_step b2 h227
    have b4 : wheelUpsilonUpperBlock 100000000 224 4 = 100884956 := wheelUpsilonUpperBlock_step b3 h228
    have b5 : wheelUpsilonUpperBlock 100000000 224 5 = 201762149 := wheelUpsilonUpperBlock_step b4 h229
    have b6 : wheelUpsilonUpperBlock 100000000 224 6 = 201762149 := wheelUpsilonUpperBlock_step b5 h230
    have b7 : wheelUpsilonUpperBlock 100000000 224 7 = 201762149 := wheelUpsilonUpperBlock_step b6 h231
    have b8 : wheelUpsilonUpperBlock 100000000 224 8 = 201762149 := wheelUpsilonUpperBlock_step b7 h232
    have b9 : wheelUpsilonUpperBlock 100000000 224 9 = 302624218 := wheelUpsilonUpperBlock_step b8 h233
    have b10 : wheelUpsilonUpperBlock 100000000 224 10 = 302624218 := wheelUpsilonUpperBlock_step b9 h234
    have b11 : wheelUpsilonUpperBlock 100000000 224 11 = 302624218 := wheelUpsilonUpperBlock_step b10 h235
    have b12 : wheelUpsilonUpperBlock 100000000 224 12 = 302624218 := wheelUpsilonUpperBlock_step b11 h236
    have b13 : wheelUpsilonUpperBlock 100000000 224 13 = 302624218 := wheelUpsilonUpperBlock_step b12 h237
    have b14 : wheelUpsilonUpperBlock 100000000 224 14 = 302624218 := wheelUpsilonUpperBlock_step b13 h238
    have b15 : wheelUpsilonUpperBlock 100000000 224 15 = 403464555 := wheelUpsilonUpperBlock_step b14 h239
    have b16 : wheelUpsilonUpperBlock 100000000 224 16 = 403464555 := wheelUpsilonUpperBlock_step b15 h240
    exact b16
  ·
    have h241 : wheelUpsilonUpperTerm 100000000 241 = 100833334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h242 : wheelUpsilonUpperTerm 100000000 242 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h243 : wheelUpsilonUpperTerm 100000000 243 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h244 : wheelUpsilonUpperTerm 100000000 244 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h245 : wheelUpsilonUpperTerm 100000000 245 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h246 : wheelUpsilonUpperTerm 100000000 246 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h247 : wheelUpsilonUpperTerm 100000000 247 = 129629630 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h248 : wheelUpsilonUpperTerm 100000000 248 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h249 : wheelUpsilonUpperTerm 100000000 249 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h250 : wheelUpsilonUpperTerm 100000000 250 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h251 : wheelUpsilonUpperTerm 100000000 251 = 100800001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h252 : wheelUpsilonUpperTerm 100000000 252 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h253 : wheelUpsilonUpperTerm 100000000 253 = 130909091 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h254 : wheelUpsilonUpperTerm 100000000 254 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h255 : wheelUpsilonUpperTerm 100000000 255 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h256 : wheelUpsilonUpperTerm 100000000 256 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 240 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 240 1 = 100833334 := wheelUpsilonUpperBlock_step b0 h241
    have b2 : wheelUpsilonUpperBlock 100000000 240 2 = 100833334 := wheelUpsilonUpperBlock_step b1 h242
    have b3 : wheelUpsilonUpperBlock 100000000 240 3 = 100833334 := wheelUpsilonUpperBlock_step b2 h243
    have b4 : wheelUpsilonUpperBlock 100000000 240 4 = 100833334 := wheelUpsilonUpperBlock_step b3 h244
    have b5 : wheelUpsilonUpperBlock 100000000 240 5 = 100833334 := wheelUpsilonUpperBlock_step b4 h245
    have b6 : wheelUpsilonUpperBlock 100000000 240 6 = 100833334 := wheelUpsilonUpperBlock_step b5 h246
    have b7 : wheelUpsilonUpperBlock 100000000 240 7 = 230462964 := wheelUpsilonUpperBlock_step b6 h247
    have b8 : wheelUpsilonUpperBlock 100000000 240 8 = 230462964 := wheelUpsilonUpperBlock_step b7 h248
    have b9 : wheelUpsilonUpperBlock 100000000 240 9 = 230462964 := wheelUpsilonUpperBlock_step b8 h249
    have b10 : wheelUpsilonUpperBlock 100000000 240 10 = 230462964 := wheelUpsilonUpperBlock_step b9 h250
    have b11 : wheelUpsilonUpperBlock 100000000 240 11 = 331262965 := wheelUpsilonUpperBlock_step b10 h251
    have b12 : wheelUpsilonUpperBlock 100000000 240 12 = 331262965 := wheelUpsilonUpperBlock_step b11 h252
    have b13 : wheelUpsilonUpperBlock 100000000 240 13 = 462172056 := wheelUpsilonUpperBlock_step b12 h253
    have b14 : wheelUpsilonUpperBlock 100000000 240 14 = 462172056 := wheelUpsilonUpperBlock_step b13 h254
    have b15 : wheelUpsilonUpperBlock 100000000 240 15 = 462172056 := wheelUpsilonUpperBlock_step b14 h255
    have b16 : wheelUpsilonUpperBlock 100000000 240 16 = 462172056 := wheelUpsilonUpperBlock_step b15 h256
    exact b16
  ·
    have h257 : wheelUpsilonUpperTerm 100000000 257 = 100781251 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h258 : wheelUpsilonUpperTerm 100000000 258 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h259 : wheelUpsilonUpperTerm 100000000 259 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h260 : wheelUpsilonUpperTerm 100000000 260 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h261 : wheelUpsilonUpperTerm 100000000 261 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h262 : wheelUpsilonUpperTerm 100000000 262 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h263 : wheelUpsilonUpperTerm 100000000 263 = 100763359 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h264 : wheelUpsilonUpperTerm 100000000 264 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h265 : wheelUpsilonUpperTerm 100000000 265 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h266 : wheelUpsilonUpperTerm 100000000 266 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h267 : wheelUpsilonUpperTerm 100000000 267 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h268 : wheelUpsilonUpperTerm 100000000 268 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h269 : wheelUpsilonUpperTerm 100000000 269 = 100746269 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h270 : wheelUpsilonUpperTerm 100000000 270 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h271 : wheelUpsilonUpperTerm 100000000 271 = 100740741 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h272 : wheelUpsilonUpperTerm 100000000 272 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h273 : wheelUpsilonUpperTerm 100000000 273 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h274 : wheelUpsilonUpperTerm 100000000 274 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h275 : wheelUpsilonUpperTerm 100000000 275 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h276 : wheelUpsilonUpperTerm 100000000 276 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h277 : wheelUpsilonUpperTerm 100000000 277 = 100724638 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h278 : wheelUpsilonUpperTerm 100000000 278 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h279 : wheelUpsilonUpperTerm 100000000 279 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h280 : wheelUpsilonUpperTerm 100000000 280 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h281 : wheelUpsilonUpperTerm 100000000 281 = 100714286 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h282 : wheelUpsilonUpperTerm 100000000 282 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h283 : wheelUpsilonUpperTerm 100000000 283 = 100709220 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h284 : wheelUpsilonUpperTerm 100000000 284 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h285 : wheelUpsilonUpperTerm 100000000 285 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h286 : wheelUpsilonUpperTerm 100000000 286 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h287 : wheelUpsilonUpperTerm 100000000 287 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h288 : wheelUpsilonUpperTerm 100000000 288 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 256 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 256 1 = 100781251 := wheelUpsilonUpperBlock_step b0 h257
    have b2 : wheelUpsilonUpperBlock 100000000 256 2 = 100781251 := wheelUpsilonUpperBlock_step b1 h258
    have b3 : wheelUpsilonUpperBlock 100000000 256 3 = 100781251 := wheelUpsilonUpperBlock_step b2 h259
    have b4 : wheelUpsilonUpperBlock 100000000 256 4 = 100781251 := wheelUpsilonUpperBlock_step b3 h260
    have b5 : wheelUpsilonUpperBlock 100000000 256 5 = 100781251 := wheelUpsilonUpperBlock_step b4 h261
    have b6 : wheelUpsilonUpperBlock 100000000 256 6 = 100781251 := wheelUpsilonUpperBlock_step b5 h262
    have b7 : wheelUpsilonUpperBlock 100000000 256 7 = 201544610 := wheelUpsilonUpperBlock_step b6 h263
    have b8 : wheelUpsilonUpperBlock 100000000 256 8 = 201544610 := wheelUpsilonUpperBlock_step b7 h264
    have b9 : wheelUpsilonUpperBlock 100000000 256 9 = 201544610 := wheelUpsilonUpperBlock_step b8 h265
    have b10 : wheelUpsilonUpperBlock 100000000 256 10 = 201544610 := wheelUpsilonUpperBlock_step b9 h266
    have b11 : wheelUpsilonUpperBlock 100000000 256 11 = 201544610 := wheelUpsilonUpperBlock_step b10 h267
    have b12 : wheelUpsilonUpperBlock 100000000 256 12 = 201544610 := wheelUpsilonUpperBlock_step b11 h268
    have b13 : wheelUpsilonUpperBlock 100000000 256 13 = 302290879 := wheelUpsilonUpperBlock_step b12 h269
    have b14 : wheelUpsilonUpperBlock 100000000 256 14 = 302290879 := wheelUpsilonUpperBlock_step b13 h270
    have b15 : wheelUpsilonUpperBlock 100000000 256 15 = 403031620 := wheelUpsilonUpperBlock_step b14 h271
    have b16 : wheelUpsilonUpperBlock 100000000 256 16 = 403031620 := wheelUpsilonUpperBlock_step b15 h272
    have b17 : wheelUpsilonUpperBlock 100000000 256 17 = 403031620 := wheelUpsilonUpperBlock_step b16 h273
    have b18 : wheelUpsilonUpperBlock 100000000 256 18 = 403031620 := wheelUpsilonUpperBlock_step b17 h274
    have b19 : wheelUpsilonUpperBlock 100000000 256 19 = 403031620 := wheelUpsilonUpperBlock_step b18 h275
    have b20 : wheelUpsilonUpperBlock 100000000 256 20 = 403031620 := wheelUpsilonUpperBlock_step b19 h276
    have b21 : wheelUpsilonUpperBlock 100000000 256 21 = 503756258 := wheelUpsilonUpperBlock_step b20 h277
    have b22 : wheelUpsilonUpperBlock 100000000 256 22 = 503756258 := wheelUpsilonUpperBlock_step b21 h278
    have b23 : wheelUpsilonUpperBlock 100000000 256 23 = 503756258 := wheelUpsilonUpperBlock_step b22 h279
    have b24 : wheelUpsilonUpperBlock 100000000 256 24 = 503756258 := wheelUpsilonUpperBlock_step b23 h280
    have b25 : wheelUpsilonUpperBlock 100000000 256 25 = 604470544 := wheelUpsilonUpperBlock_step b24 h281
    have b26 : wheelUpsilonUpperBlock 100000000 256 26 = 604470544 := wheelUpsilonUpperBlock_step b25 h282
    have b27 : wheelUpsilonUpperBlock 100000000 256 27 = 705179764 := wheelUpsilonUpperBlock_step b26 h283
    have b28 : wheelUpsilonUpperBlock 100000000 256 28 = 705179764 := wheelUpsilonUpperBlock_step b27 h284
    have b29 : wheelUpsilonUpperBlock 100000000 256 29 = 705179764 := wheelUpsilonUpperBlock_step b28 h285
    have b30 : wheelUpsilonUpperBlock 100000000 256 30 = 705179764 := wheelUpsilonUpperBlock_step b29 h286
    have b31 : wheelUpsilonUpperBlock 100000000 256 31 = 705179764 := wheelUpsilonUpperBlock_step b30 h287
    have b32 : wheelUpsilonUpperBlock 100000000 256 32 = 705179764 := wheelUpsilonUpperBlock_step b31 h288
    exact b32

end Subcubic.Wheel210.UpsilonFinite
