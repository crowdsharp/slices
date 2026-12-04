import Subcubic.Wheel210FinitePart03

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_04 :
    wheelScaledBlock 100000000 143 27 = 3203058 ∧
    wheelScaledBlock 100000000 170 22 = 2850062 ∧
    wheelScaledBlock 100000000 192 2 = 520833 ∧
    wheelScaledBlock 100000000 194 28 = 2567832 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h144 : wheelScaledTerm 100000000 144 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h145 : wheelScaledTerm 100000000 145 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h146 : wheelScaledTerm 100000000 146 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h147 : wheelScaledTerm 100000000 147 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h148 : wheelScaledTerm 100000000 148 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h149 : wheelScaledTerm 100000000 149 = 675675 := by
      rw [wheelScaledTerm_of_factors _ _ [149] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h150 : wheelScaledTerm 100000000 150 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h151 : wheelScaledTerm 100000000 151 = 666666 := by
      rw [wheelScaledTerm_of_factors _ _ [151] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h152 : wheelScaledTerm 100000000 152 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h153 : wheelScaledTerm 100000000 153 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h154 : wheelScaledTerm 100000000 154 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h155 : wheelScaledTerm 100000000 155 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h156 : wheelScaledTerm 100000000 156 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h157 : wheelScaledTerm 100000000 157 = 641025 := by
      rw [wheelScaledTerm_of_factors _ _ [157] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h158 : wheelScaledTerm 100000000 158 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h159 : wheelScaledTerm 100000000 159 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h160 : wheelScaledTerm 100000000 160 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h161 : wheelScaledTerm 100000000 161 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h162 : wheelScaledTerm 100000000 162 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h163 : wheelScaledTerm 100000000 163 = 617283 := by
      rw [wheelScaledTerm_of_factors _ _ [163] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h164 : wheelScaledTerm 100000000 164 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h165 : wheelScaledTerm 100000000 165 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h166 : wheelScaledTerm 100000000 166 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h167 : wheelScaledTerm 100000000 167 = 602409 := by
      rw [wheelScaledTerm_of_factors _ _ [167] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h168 : wheelScaledTerm 100000000 168 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h169 : wheelScaledTerm 100000000 169 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [13,13] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h170 : wheelScaledTerm 100000000 170 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 143 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 143 1 = 0 := wheelScaledBlock_step b0 h144
    have b2 : wheelScaledBlock 100000000 143 2 = 0 := wheelScaledBlock_step b1 h145
    have b3 : wheelScaledBlock 100000000 143 3 = 0 := wheelScaledBlock_step b2 h146
    have b4 : wheelScaledBlock 100000000 143 4 = 0 := wheelScaledBlock_step b3 h147
    have b5 : wheelScaledBlock 100000000 143 5 = 0 := wheelScaledBlock_step b4 h148
    have b6 : wheelScaledBlock 100000000 143 6 = 675675 := wheelScaledBlock_step b5 h149
    have b7 : wheelScaledBlock 100000000 143 7 = 675675 := wheelScaledBlock_step b6 h150
    have b8 : wheelScaledBlock 100000000 143 8 = 1342341 := wheelScaledBlock_step b7 h151
    have b9 : wheelScaledBlock 100000000 143 9 = 1342341 := wheelScaledBlock_step b8 h152
    have b10 : wheelScaledBlock 100000000 143 10 = 1342341 := wheelScaledBlock_step b9 h153
    have b11 : wheelScaledBlock 100000000 143 11 = 1342341 := wheelScaledBlock_step b10 h154
    have b12 : wheelScaledBlock 100000000 143 12 = 1342341 := wheelScaledBlock_step b11 h155
    have b13 : wheelScaledBlock 100000000 143 13 = 1342341 := wheelScaledBlock_step b12 h156
    have b14 : wheelScaledBlock 100000000 143 14 = 1983366 := wheelScaledBlock_step b13 h157
    have b15 : wheelScaledBlock 100000000 143 15 = 1983366 := wheelScaledBlock_step b14 h158
    have b16 : wheelScaledBlock 100000000 143 16 = 1983366 := wheelScaledBlock_step b15 h159
    have b17 : wheelScaledBlock 100000000 143 17 = 1983366 := wheelScaledBlock_step b16 h160
    have b18 : wheelScaledBlock 100000000 143 18 = 1983366 := wheelScaledBlock_step b17 h161
    have b19 : wheelScaledBlock 100000000 143 19 = 1983366 := wheelScaledBlock_step b18 h162
    have b20 : wheelScaledBlock 100000000 143 20 = 2600649 := wheelScaledBlock_step b19 h163
    have b21 : wheelScaledBlock 100000000 143 21 = 2600649 := wheelScaledBlock_step b20 h164
    have b22 : wheelScaledBlock 100000000 143 22 = 2600649 := wheelScaledBlock_step b21 h165
    have b23 : wheelScaledBlock 100000000 143 23 = 2600649 := wheelScaledBlock_step b22 h166
    have b24 : wheelScaledBlock 100000000 143 24 = 3203058 := wheelScaledBlock_step b23 h167
    have b25 : wheelScaledBlock 100000000 143 25 = 3203058 := wheelScaledBlock_step b24 h168
    have b26 : wheelScaledBlock 100000000 143 26 = 3203058 := wheelScaledBlock_step b25 h169
    have b27 : wheelScaledBlock 100000000 143 27 = 3203058 := wheelScaledBlock_step b26 h170
    exact b27
  ·
    have h171 : wheelScaledTerm 100000000 171 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h172 : wheelScaledTerm 100000000 172 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h173 : wheelScaledTerm 100000000 173 = 581395 := by
      rw [wheelScaledTerm_of_factors _ _ [173] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h174 : wheelScaledTerm 100000000 174 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h175 : wheelScaledTerm 100000000 175 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h176 : wheelScaledTerm 100000000 176 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h177 : wheelScaledTerm 100000000 177 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h178 : wheelScaledTerm 100000000 178 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h179 : wheelScaledTerm 100000000 179 = 561797 := by
      rw [wheelScaledTerm_of_factors _ _ [179] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h180 : wheelScaledTerm 100000000 180 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h181 : wheelScaledTerm 100000000 181 = 555555 := by
      rw [wheelScaledTerm_of_factors _ _ [181] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h182 : wheelScaledTerm 100000000 182 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h183 : wheelScaledTerm 100000000 183 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h184 : wheelScaledTerm 100000000 184 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h185 : wheelScaledTerm 100000000 185 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h186 : wheelScaledTerm 100000000 186 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h187 : wheelScaledTerm 100000000 187 = 625000 := by
      rw [wheelScaledTerm_of_factors _ _ [11,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h188 : wheelScaledTerm 100000000 188 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h189 : wheelScaledTerm 100000000 189 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h190 : wheelScaledTerm 100000000 190 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h191 : wheelScaledTerm 100000000 191 = 526315 := by
      rw [wheelScaledTerm_of_factors _ _ [191] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h192 : wheelScaledTerm 100000000 192 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 170 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 170 1 = 0 := wheelScaledBlock_step b0 h171
    have b2 : wheelScaledBlock 100000000 170 2 = 0 := wheelScaledBlock_step b1 h172
    have b3 : wheelScaledBlock 100000000 170 3 = 581395 := wheelScaledBlock_step b2 h173
    have b4 : wheelScaledBlock 100000000 170 4 = 581395 := wheelScaledBlock_step b3 h174
    have b5 : wheelScaledBlock 100000000 170 5 = 581395 := wheelScaledBlock_step b4 h175
    have b6 : wheelScaledBlock 100000000 170 6 = 581395 := wheelScaledBlock_step b5 h176
    have b7 : wheelScaledBlock 100000000 170 7 = 581395 := wheelScaledBlock_step b6 h177
    have b8 : wheelScaledBlock 100000000 170 8 = 581395 := wheelScaledBlock_step b7 h178
    have b9 : wheelScaledBlock 100000000 170 9 = 1143192 := wheelScaledBlock_step b8 h179
    have b10 : wheelScaledBlock 100000000 170 10 = 1143192 := wheelScaledBlock_step b9 h180
    have b11 : wheelScaledBlock 100000000 170 11 = 1698747 := wheelScaledBlock_step b10 h181
    have b12 : wheelScaledBlock 100000000 170 12 = 1698747 := wheelScaledBlock_step b11 h182
    have b13 : wheelScaledBlock 100000000 170 13 = 1698747 := wheelScaledBlock_step b12 h183
    have b14 : wheelScaledBlock 100000000 170 14 = 1698747 := wheelScaledBlock_step b13 h184
    have b15 : wheelScaledBlock 100000000 170 15 = 1698747 := wheelScaledBlock_step b14 h185
    have b16 : wheelScaledBlock 100000000 170 16 = 1698747 := wheelScaledBlock_step b15 h186
    have b17 : wheelScaledBlock 100000000 170 17 = 2323747 := wheelScaledBlock_step b16 h187
    have b18 : wheelScaledBlock 100000000 170 18 = 2323747 := wheelScaledBlock_step b17 h188
    have b19 : wheelScaledBlock 100000000 170 19 = 2323747 := wheelScaledBlock_step b18 h189
    have b20 : wheelScaledBlock 100000000 170 20 = 2323747 := wheelScaledBlock_step b19 h190
    have b21 : wheelScaledBlock 100000000 170 21 = 2850062 := wheelScaledBlock_step b20 h191
    have b22 : wheelScaledBlock 100000000 170 22 = 2850062 := wheelScaledBlock_step b21 h192
    exact b22
  ·
    have h193 : wheelScaledTerm 100000000 193 = 520833 := by
      rw [wheelScaledTerm_of_factors _ _ [193] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h194 : wheelScaledTerm 100000000 194 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 192 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 192 1 = 520833 := wheelScaledBlock_step b0 h193
    have b2 : wheelScaledBlock 100000000 192 2 = 520833 := wheelScaledBlock_step b1 h194
    exact b2
  ·
    have h195 : wheelScaledTerm 100000000 195 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h196 : wheelScaledTerm 100000000 196 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h197 : wheelScaledTerm 100000000 197 = 510204 := by
      rw [wheelScaledTerm_of_factors _ _ [197] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h198 : wheelScaledTerm 100000000 198 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h199 : wheelScaledTerm 100000000 199 = 505050 := by
      rw [wheelScaledTerm_of_factors _ _ [199] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h200 : wheelScaledTerm 100000000 200 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h201 : wheelScaledTerm 100000000 201 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h202 : wheelScaledTerm 100000000 202 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h203 : wheelScaledTerm 100000000 203 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h204 : wheelScaledTerm 100000000 204 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h205 : wheelScaledTerm 100000000 205 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h206 : wheelScaledTerm 100000000 206 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h207 : wheelScaledTerm 100000000 207 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h208 : wheelScaledTerm 100000000 208 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h209 : wheelScaledTerm 100000000 209 = 555555 := by
      rw [wheelScaledTerm_of_factors _ _ [11,19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h210 : wheelScaledTerm 100000000 210 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h211 : wheelScaledTerm 100000000 211 = 476190 := by
      rw [wheelScaledTerm_of_factors _ _ [211] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h212 : wheelScaledTerm 100000000 212 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h213 : wheelScaledTerm 100000000 213 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h214 : wheelScaledTerm 100000000 214 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h215 : wheelScaledTerm 100000000 215 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h216 : wheelScaledTerm 100000000 216 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h217 : wheelScaledTerm 100000000 217 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h218 : wheelScaledTerm 100000000 218 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h219 : wheelScaledTerm 100000000 219 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h220 : wheelScaledTerm 100000000 220 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h221 : wheelScaledTerm 100000000 221 = 520833 := by
      rw [wheelScaledTerm_of_factors _ _ [13,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h222 : wheelScaledTerm 100000000 222 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 194 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 194 1 = 0 := wheelScaledBlock_step b0 h195
    have b2 : wheelScaledBlock 100000000 194 2 = 0 := wheelScaledBlock_step b1 h196
    have b3 : wheelScaledBlock 100000000 194 3 = 510204 := wheelScaledBlock_step b2 h197
    have b4 : wheelScaledBlock 100000000 194 4 = 510204 := wheelScaledBlock_step b3 h198
    have b5 : wheelScaledBlock 100000000 194 5 = 1015254 := wheelScaledBlock_step b4 h199
    have b6 : wheelScaledBlock 100000000 194 6 = 1015254 := wheelScaledBlock_step b5 h200
    have b7 : wheelScaledBlock 100000000 194 7 = 1015254 := wheelScaledBlock_step b6 h201
    have b8 : wheelScaledBlock 100000000 194 8 = 1015254 := wheelScaledBlock_step b7 h202
    have b9 : wheelScaledBlock 100000000 194 9 = 1015254 := wheelScaledBlock_step b8 h203
    have b10 : wheelScaledBlock 100000000 194 10 = 1015254 := wheelScaledBlock_step b9 h204
    have b11 : wheelScaledBlock 100000000 194 11 = 1015254 := wheelScaledBlock_step b10 h205
    have b12 : wheelScaledBlock 100000000 194 12 = 1015254 := wheelScaledBlock_step b11 h206
    have b13 : wheelScaledBlock 100000000 194 13 = 1015254 := wheelScaledBlock_step b12 h207
    have b14 : wheelScaledBlock 100000000 194 14 = 1015254 := wheelScaledBlock_step b13 h208
    have b15 : wheelScaledBlock 100000000 194 15 = 1570809 := wheelScaledBlock_step b14 h209
    have b16 : wheelScaledBlock 100000000 194 16 = 1570809 := wheelScaledBlock_step b15 h210
    have b17 : wheelScaledBlock 100000000 194 17 = 2046999 := wheelScaledBlock_step b16 h211
    have b18 : wheelScaledBlock 100000000 194 18 = 2046999 := wheelScaledBlock_step b17 h212
    have b19 : wheelScaledBlock 100000000 194 19 = 2046999 := wheelScaledBlock_step b18 h213
    have b20 : wheelScaledBlock 100000000 194 20 = 2046999 := wheelScaledBlock_step b19 h214
    have b21 : wheelScaledBlock 100000000 194 21 = 2046999 := wheelScaledBlock_step b20 h215
    have b22 : wheelScaledBlock 100000000 194 22 = 2046999 := wheelScaledBlock_step b21 h216
    have b23 : wheelScaledBlock 100000000 194 23 = 2046999 := wheelScaledBlock_step b22 h217
    have b24 : wheelScaledBlock 100000000 194 24 = 2046999 := wheelScaledBlock_step b23 h218
    have b25 : wheelScaledBlock 100000000 194 25 = 2046999 := wheelScaledBlock_step b24 h219
    have b26 : wheelScaledBlock 100000000 194 26 = 2046999 := wheelScaledBlock_step b25 h220
    have b27 : wheelScaledBlock 100000000 194 27 = 2567832 := wheelScaledBlock_step b26 h221
    have b28 : wheelScaledBlock 100000000 194 28 = 2567832 := wheelScaledBlock_step b27 h222
    exact b28

end Subcubic.Wheel210.Finite
