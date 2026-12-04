import Subcubic.SelbergPrefixPart02

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_04 :
    selbergScaledBlock 100000000 192 12 = 3930566 ∧
    selbergScaledBlock 100000000 204 20 = 5187550 ∧
    selbergScaledBlock 100000000 224 14 = 3329943 ∧
    selbergScaledBlock 100000000 238 18 = 3545347 ∧
    selbergScaledBlock 100000000 256 27 = 4796233 ∧
    selbergScaledBlock 100000000 283 5 = 1111110 ∧
    selbergScaledBlock 100000000 288 32 = 5120292 ∧
    selbergScaledBlock 100000000 320 14 = 1947230 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h193 : selbergScaledTerm 100000000 193 = 520833 := by
      rw [selbergScaledTerm_of_factors _ _ [193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h194 : selbergScaledTerm 100000000 194 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h195 : selbergScaledTerm 100000000 195 = 1041666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h196 : selbergScaledTerm 100000000 196 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h197 : selbergScaledTerm 100000000 197 = 510204 := by
      rw [selbergScaledTerm_of_factors _ _ [197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h198 : selbergScaledTerm 100000000 198 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h199 : selbergScaledTerm 100000000 199 = 505050 := by
      rw [selbergScaledTerm_of_factors _ _ [199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h200 : selbergScaledTerm 100000000 200 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h201 : selbergScaledTerm 100000000 201 = 757575 := by
      rw [selbergScaledTerm_of_factors _ _ [3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h202 : selbergScaledTerm 100000000 202 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h203 : selbergScaledTerm 100000000 203 = 595238 := by
      rw [selbergScaledTerm_of_factors _ _ [7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h204 : selbergScaledTerm 100000000 204 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 192 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 192 1 = 520833 := selbergScaledBlock_step b0 h193
    have b2 : selbergScaledBlock 100000000 192 2 = 520833 := selbergScaledBlock_step b1 h194
    have b3 : selbergScaledBlock 100000000 192 3 = 1562499 := selbergScaledBlock_step b2 h195
    have b4 : selbergScaledBlock 100000000 192 4 = 1562499 := selbergScaledBlock_step b3 h196
    have b5 : selbergScaledBlock 100000000 192 5 = 2072703 := selbergScaledBlock_step b4 h197
    have b6 : selbergScaledBlock 100000000 192 6 = 2072703 := selbergScaledBlock_step b5 h198
    have b7 : selbergScaledBlock 100000000 192 7 = 2577753 := selbergScaledBlock_step b6 h199
    have b8 : selbergScaledBlock 100000000 192 8 = 2577753 := selbergScaledBlock_step b7 h200
    have b9 : selbergScaledBlock 100000000 192 9 = 3335328 := selbergScaledBlock_step b8 h201
    have b10 : selbergScaledBlock 100000000 192 10 = 3335328 := selbergScaledBlock_step b9 h202
    have b11 : selbergScaledBlock 100000000 192 11 = 3930566 := selbergScaledBlock_step b10 h203
    have b12 : selbergScaledBlock 100000000 192 12 = 3930566 := selbergScaledBlock_step b11 h204
    exact b12
  ·
    have h205 : selbergScaledTerm 100000000 205 = 625000 := by
      rw [selbergScaledTerm_of_factors _ _ [5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h206 : selbergScaledTerm 100000000 206 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h207 : selbergScaledTerm 100000000 207 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h208 : selbergScaledTerm 100000000 208 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h209 : selbergScaledTerm 100000000 209 = 555555 := by
      rw [selbergScaledTerm_of_factors _ _ [11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h210 : selbergScaledTerm 100000000 210 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h211 : selbergScaledTerm 100000000 211 = 476190 := by
      rw [selbergScaledTerm_of_factors _ _ [211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h212 : selbergScaledTerm 100000000 212 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h213 : selbergScaledTerm 100000000 213 = 714285 := by
      rw [selbergScaledTerm_of_factors _ _ [3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h214 : selbergScaledTerm 100000000 214 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h215 : selbergScaledTerm 100000000 215 = 595238 := by
      rw [selbergScaledTerm_of_factors _ _ [5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h216 : selbergScaledTerm 100000000 216 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h217 : selbergScaledTerm 100000000 217 = 555555 := by
      rw [selbergScaledTerm_of_factors _ _ [7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h218 : selbergScaledTerm 100000000 218 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h219 : selbergScaledTerm 100000000 219 = 694444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h220 : selbergScaledTerm 100000000 220 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h221 : selbergScaledTerm 100000000 221 = 520833 := by
      rw [selbergScaledTerm_of_factors _ _ [13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h222 : selbergScaledTerm 100000000 222 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h223 : selbergScaledTerm 100000000 223 = 450450 := by
      rw [selbergScaledTerm_of_factors _ _ [223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h224 : selbergScaledTerm 100000000 224 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 204 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 204 1 = 625000 := selbergScaledBlock_step b0 h205
    have b2 : selbergScaledBlock 100000000 204 2 = 625000 := selbergScaledBlock_step b1 h206
    have b3 : selbergScaledBlock 100000000 204 3 = 625000 := selbergScaledBlock_step b2 h207
    have b4 : selbergScaledBlock 100000000 204 4 = 625000 := selbergScaledBlock_step b3 h208
    have b5 : selbergScaledBlock 100000000 204 5 = 1180555 := selbergScaledBlock_step b4 h209
    have b6 : selbergScaledBlock 100000000 204 6 = 1180555 := selbergScaledBlock_step b5 h210
    have b7 : selbergScaledBlock 100000000 204 7 = 1656745 := selbergScaledBlock_step b6 h211
    have b8 : selbergScaledBlock 100000000 204 8 = 1656745 := selbergScaledBlock_step b7 h212
    have b9 : selbergScaledBlock 100000000 204 9 = 2371030 := selbergScaledBlock_step b8 h213
    have b10 : selbergScaledBlock 100000000 204 10 = 2371030 := selbergScaledBlock_step b9 h214
    have b11 : selbergScaledBlock 100000000 204 11 = 2966268 := selbergScaledBlock_step b10 h215
    have b12 : selbergScaledBlock 100000000 204 12 = 2966268 := selbergScaledBlock_step b11 h216
    have b13 : selbergScaledBlock 100000000 204 13 = 3521823 := selbergScaledBlock_step b12 h217
    have b14 : selbergScaledBlock 100000000 204 14 = 3521823 := selbergScaledBlock_step b13 h218
    have b15 : selbergScaledBlock 100000000 204 15 = 4216267 := selbergScaledBlock_step b14 h219
    have b16 : selbergScaledBlock 100000000 204 16 = 4216267 := selbergScaledBlock_step b15 h220
    have b17 : selbergScaledBlock 100000000 204 17 = 4737100 := selbergScaledBlock_step b16 h221
    have b18 : selbergScaledBlock 100000000 204 18 = 4737100 := selbergScaledBlock_step b17 h222
    have b19 : selbergScaledBlock 100000000 204 19 = 5187550 := selbergScaledBlock_step b18 h223
    have b20 : selbergScaledBlock 100000000 204 20 = 5187550 := selbergScaledBlock_step b19 h224
    exact b20
  ·
    have h225 : selbergScaledTerm 100000000 225 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h226 : selbergScaledTerm 100000000 226 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h227 : selbergScaledTerm 100000000 227 = 442477 := by
      rw [selbergScaledTerm_of_factors _ _ [227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h228 : selbergScaledTerm 100000000 228 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h229 : selbergScaledTerm 100000000 229 = 438596 := by
      rw [selbergScaledTerm_of_factors _ _ [229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h230 : selbergScaledTerm 100000000 230 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h231 : selbergScaledTerm 100000000 231 = 833333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h232 : selbergScaledTerm 100000000 232 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h233 : selbergScaledTerm 100000000 233 = 431034 := by
      rw [selbergScaledTerm_of_factors _ _ [233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h234 : selbergScaledTerm 100000000 234 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h235 : selbergScaledTerm 100000000 235 = 543478 := by
      rw [selbergScaledTerm_of_factors _ _ [5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h236 : selbergScaledTerm 100000000 236 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h237 : selbergScaledTerm 100000000 237 = 641025 := by
      rw [selbergScaledTerm_of_factors _ _ [3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h238 : selbergScaledTerm 100000000 238 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 224 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 224 1 = 0 := selbergScaledBlock_step b0 h225
    have b2 : selbergScaledBlock 100000000 224 2 = 0 := selbergScaledBlock_step b1 h226
    have b3 : selbergScaledBlock 100000000 224 3 = 442477 := selbergScaledBlock_step b2 h227
    have b4 : selbergScaledBlock 100000000 224 4 = 442477 := selbergScaledBlock_step b3 h228
    have b5 : selbergScaledBlock 100000000 224 5 = 881073 := selbergScaledBlock_step b4 h229
    have b6 : selbergScaledBlock 100000000 224 6 = 881073 := selbergScaledBlock_step b5 h230
    have b7 : selbergScaledBlock 100000000 224 7 = 1714406 := selbergScaledBlock_step b6 h231
    have b8 : selbergScaledBlock 100000000 224 8 = 1714406 := selbergScaledBlock_step b7 h232
    have b9 : selbergScaledBlock 100000000 224 9 = 2145440 := selbergScaledBlock_step b8 h233
    have b10 : selbergScaledBlock 100000000 224 10 = 2145440 := selbergScaledBlock_step b9 h234
    have b11 : selbergScaledBlock 100000000 224 11 = 2688918 := selbergScaledBlock_step b10 h235
    have b12 : selbergScaledBlock 100000000 224 12 = 2688918 := selbergScaledBlock_step b11 h236
    have b13 : selbergScaledBlock 100000000 224 13 = 3329943 := selbergScaledBlock_step b12 h237
    have b14 : selbergScaledBlock 100000000 224 14 = 3329943 := selbergScaledBlock_step b13 h238
    exact b14
  ·
    have h239 : selbergScaledTerm 100000000 239 = 420168 := by
      rw [selbergScaledTerm_of_factors _ _ [239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h240 : selbergScaledTerm 100000000 240 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h241 : selbergScaledTerm 100000000 241 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h242 : selbergScaledTerm 100000000 242 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h243 : selbergScaledTerm 100000000 243 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h244 : selbergScaledTerm 100000000 244 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h245 : selbergScaledTerm 100000000 245 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h246 : selbergScaledTerm 100000000 246 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h247 : selbergScaledTerm 100000000 247 = 462962 := by
      rw [selbergScaledTerm_of_factors _ _ [13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h248 : selbergScaledTerm 100000000 248 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h249 : selbergScaledTerm 100000000 249 = 609756 := by
      rw [selbergScaledTerm_of_factors _ _ [3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h250 : selbergScaledTerm 100000000 250 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h251 : selbergScaledTerm 100000000 251 = 400000 := by
      rw [selbergScaledTerm_of_factors _ _ [251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h252 : selbergScaledTerm 100000000 252 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h253 : selbergScaledTerm 100000000 253 = 454545 := by
      rw [selbergScaledTerm_of_factors _ _ [11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h254 : selbergScaledTerm 100000000 254 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h255 : selbergScaledTerm 100000000 255 = 781250 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h256 : selbergScaledTerm 100000000 256 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 238 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 238 1 = 420168 := selbergScaledBlock_step b0 h239
    have b2 : selbergScaledBlock 100000000 238 2 = 420168 := selbergScaledBlock_step b1 h240
    have b3 : selbergScaledBlock 100000000 238 3 = 836834 := selbergScaledBlock_step b2 h241
    have b4 : selbergScaledBlock 100000000 238 4 = 836834 := selbergScaledBlock_step b3 h242
    have b5 : selbergScaledBlock 100000000 238 5 = 836834 := selbergScaledBlock_step b4 h243
    have b6 : selbergScaledBlock 100000000 238 6 = 836834 := selbergScaledBlock_step b5 h244
    have b7 : selbergScaledBlock 100000000 238 7 = 836834 := selbergScaledBlock_step b6 h245
    have b8 : selbergScaledBlock 100000000 238 8 = 836834 := selbergScaledBlock_step b7 h246
    have b9 : selbergScaledBlock 100000000 238 9 = 1299796 := selbergScaledBlock_step b8 h247
    have b10 : selbergScaledBlock 100000000 238 10 = 1299796 := selbergScaledBlock_step b9 h248
    have b11 : selbergScaledBlock 100000000 238 11 = 1909552 := selbergScaledBlock_step b10 h249
    have b12 : selbergScaledBlock 100000000 238 12 = 1909552 := selbergScaledBlock_step b11 h250
    have b13 : selbergScaledBlock 100000000 238 13 = 2309552 := selbergScaledBlock_step b12 h251
    have b14 : selbergScaledBlock 100000000 238 14 = 2309552 := selbergScaledBlock_step b13 h252
    have b15 : selbergScaledBlock 100000000 238 15 = 2764097 := selbergScaledBlock_step b14 h253
    have b16 : selbergScaledBlock 100000000 238 16 = 2764097 := selbergScaledBlock_step b15 h254
    have b17 : selbergScaledBlock 100000000 238 17 = 3545347 := selbergScaledBlock_step b16 h255
    have b18 : selbergScaledBlock 100000000 238 18 = 3545347 := selbergScaledBlock_step b17 h256
    exact b18
  ·
    have h257 : selbergScaledTerm 100000000 257 = 390625 := by
      rw [selbergScaledTerm_of_factors _ _ [257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h258 : selbergScaledTerm 100000000 258 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h259 : selbergScaledTerm 100000000 259 = 462962 := by
      rw [selbergScaledTerm_of_factors _ _ [7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h260 : selbergScaledTerm 100000000 260 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h261 : selbergScaledTerm 100000000 261 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h262 : selbergScaledTerm 100000000 262 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h263 : selbergScaledTerm 100000000 263 = 381679 := by
      rw [selbergScaledTerm_of_factors _ _ [263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h264 : selbergScaledTerm 100000000 264 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h265 : selbergScaledTerm 100000000 265 = 480769 := by
      rw [selbergScaledTerm_of_factors _ _ [5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h266 : selbergScaledTerm 100000000 266 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h267 : selbergScaledTerm 100000000 267 = 568181 := by
      rw [selbergScaledTerm_of_factors _ _ [3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h268 : selbergScaledTerm 100000000 268 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h269 : selbergScaledTerm 100000000 269 = 373134 := by
      rw [selbergScaledTerm_of_factors _ _ [269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h270 : selbergScaledTerm 100000000 270 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h271 : selbergScaledTerm 100000000 271 = 370370 := by
      rw [selbergScaledTerm_of_factors _ _ [271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h272 : selbergScaledTerm 100000000 272 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h273 : selbergScaledTerm 100000000 273 = 694444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h274 : selbergScaledTerm 100000000 274 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h275 : selbergScaledTerm 100000000 275 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h276 : selbergScaledTerm 100000000 276 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h277 : selbergScaledTerm 100000000 277 = 362318 := by
      rw [selbergScaledTerm_of_factors _ _ [277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h278 : selbergScaledTerm 100000000 278 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h279 : selbergScaledTerm 100000000 279 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h280 : selbergScaledTerm 100000000 280 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h281 : selbergScaledTerm 100000000 281 = 357142 := by
      rw [selbergScaledTerm_of_factors _ _ [281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h282 : selbergScaledTerm 100000000 282 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h283 : selbergScaledTerm 100000000 283 = 354609 := by
      rw [selbergScaledTerm_of_factors _ _ [283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 256 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 256 1 = 390625 := selbergScaledBlock_step b0 h257
    have b2 : selbergScaledBlock 100000000 256 2 = 390625 := selbergScaledBlock_step b1 h258
    have b3 : selbergScaledBlock 100000000 256 3 = 853587 := selbergScaledBlock_step b2 h259
    have b4 : selbergScaledBlock 100000000 256 4 = 853587 := selbergScaledBlock_step b3 h260
    have b5 : selbergScaledBlock 100000000 256 5 = 853587 := selbergScaledBlock_step b4 h261
    have b6 : selbergScaledBlock 100000000 256 6 = 853587 := selbergScaledBlock_step b5 h262
    have b7 : selbergScaledBlock 100000000 256 7 = 1235266 := selbergScaledBlock_step b6 h263
    have b8 : selbergScaledBlock 100000000 256 8 = 1235266 := selbergScaledBlock_step b7 h264
    have b9 : selbergScaledBlock 100000000 256 9 = 1716035 := selbergScaledBlock_step b8 h265
    have b10 : selbergScaledBlock 100000000 256 10 = 1716035 := selbergScaledBlock_step b9 h266
    have b11 : selbergScaledBlock 100000000 256 11 = 2284216 := selbergScaledBlock_step b10 h267
    have b12 : selbergScaledBlock 100000000 256 12 = 2284216 := selbergScaledBlock_step b11 h268
    have b13 : selbergScaledBlock 100000000 256 13 = 2657350 := selbergScaledBlock_step b12 h269
    have b14 : selbergScaledBlock 100000000 256 14 = 2657350 := selbergScaledBlock_step b13 h270
    have b15 : selbergScaledBlock 100000000 256 15 = 3027720 := selbergScaledBlock_step b14 h271
    have b16 : selbergScaledBlock 100000000 256 16 = 3027720 := selbergScaledBlock_step b15 h272
    have b17 : selbergScaledBlock 100000000 256 17 = 3722164 := selbergScaledBlock_step b16 h273
    have b18 : selbergScaledBlock 100000000 256 18 = 3722164 := selbergScaledBlock_step b17 h274
    have b19 : selbergScaledBlock 100000000 256 19 = 3722164 := selbergScaledBlock_step b18 h275
    have b20 : selbergScaledBlock 100000000 256 20 = 3722164 := selbergScaledBlock_step b19 h276
    have b21 : selbergScaledBlock 100000000 256 21 = 4084482 := selbergScaledBlock_step b20 h277
    have b22 : selbergScaledBlock 100000000 256 22 = 4084482 := selbergScaledBlock_step b21 h278
    have b23 : selbergScaledBlock 100000000 256 23 = 4084482 := selbergScaledBlock_step b22 h279
    have b24 : selbergScaledBlock 100000000 256 24 = 4084482 := selbergScaledBlock_step b23 h280
    have b25 : selbergScaledBlock 100000000 256 25 = 4441624 := selbergScaledBlock_step b24 h281
    have b26 : selbergScaledBlock 100000000 256 26 = 4441624 := selbergScaledBlock_step b25 h282
    have b27 : selbergScaledBlock 100000000 256 27 = 4796233 := selbergScaledBlock_step b26 h283
    exact b27
  ·
    have h284 : selbergScaledTerm 100000000 284 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h285 : selbergScaledTerm 100000000 285 = 694444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h286 : selbergScaledTerm 100000000 286 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h287 : selbergScaledTerm 100000000 287 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h288 : selbergScaledTerm 100000000 288 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 283 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 283 1 = 0 := selbergScaledBlock_step b0 h284
    have b2 : selbergScaledBlock 100000000 283 2 = 694444 := selbergScaledBlock_step b1 h285
    have b3 : selbergScaledBlock 100000000 283 3 = 694444 := selbergScaledBlock_step b2 h286
    have b4 : selbergScaledBlock 100000000 283 4 = 1111110 := selbergScaledBlock_step b3 h287
    have b5 : selbergScaledBlock 100000000 283 5 = 1111110 := selbergScaledBlock_step b4 h288
    exact b5
  ·
    have h289 : selbergScaledTerm 100000000 289 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h290 : selbergScaledTerm 100000000 290 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h291 : selbergScaledTerm 100000000 291 = 520833 := by
      rw [selbergScaledTerm_of_factors _ _ [3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h292 : selbergScaledTerm 100000000 292 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h293 : selbergScaledTerm 100000000 293 = 342465 := by
      rw [selbergScaledTerm_of_factors _ _ [293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h294 : selbergScaledTerm 100000000 294 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h295 : selbergScaledTerm 100000000 295 = 431034 := by
      rw [selbergScaledTerm_of_factors _ _ [5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h296 : selbergScaledTerm 100000000 296 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h297 : selbergScaledTerm 100000000 297 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h298 : selbergScaledTerm 100000000 298 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h299 : selbergScaledTerm 100000000 299 = 378787 := by
      rw [selbergScaledTerm_of_factors _ _ [13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h300 : selbergScaledTerm 100000000 300 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h301 : selbergScaledTerm 100000000 301 = 396825 := by
      rw [selbergScaledTerm_of_factors _ _ [7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h302 : selbergScaledTerm 100000000 302 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h303 : selbergScaledTerm 100000000 303 = 500000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h304 : selbergScaledTerm 100000000 304 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h305 : selbergScaledTerm 100000000 305 = 416666 := by
      rw [selbergScaledTerm_of_factors _ _ [5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h306 : selbergScaledTerm 100000000 306 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h307 : selbergScaledTerm 100000000 307 = 326797 := by
      rw [selbergScaledTerm_of_factors _ _ [307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h308 : selbergScaledTerm 100000000 308 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h309 : selbergScaledTerm 100000000 309 = 490196 := by
      rw [selbergScaledTerm_of_factors _ _ [3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h310 : selbergScaledTerm 100000000 310 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h311 : selbergScaledTerm 100000000 311 = 322580 := by
      rw [selbergScaledTerm_of_factors _ _ [311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h312 : selbergScaledTerm 100000000 312 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h313 : selbergScaledTerm 100000000 313 = 320512 := by
      rw [selbergScaledTerm_of_factors _ _ [313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h314 : selbergScaledTerm 100000000 314 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h315 : selbergScaledTerm 100000000 315 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h316 : selbergScaledTerm 100000000 316 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h317 : selbergScaledTerm 100000000 317 = 316455 := by
      rw [selbergScaledTerm_of_factors _ _ [317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h318 : selbergScaledTerm 100000000 318 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h319 : selbergScaledTerm 100000000 319 = 357142 := by
      rw [selbergScaledTerm_of_factors _ _ [11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h320 : selbergScaledTerm 100000000 320 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 288 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 288 1 = 0 := selbergScaledBlock_step b0 h289
    have b2 : selbergScaledBlock 100000000 288 2 = 0 := selbergScaledBlock_step b1 h290
    have b3 : selbergScaledBlock 100000000 288 3 = 520833 := selbergScaledBlock_step b2 h291
    have b4 : selbergScaledBlock 100000000 288 4 = 520833 := selbergScaledBlock_step b3 h292
    have b5 : selbergScaledBlock 100000000 288 5 = 863298 := selbergScaledBlock_step b4 h293
    have b6 : selbergScaledBlock 100000000 288 6 = 863298 := selbergScaledBlock_step b5 h294
    have b7 : selbergScaledBlock 100000000 288 7 = 1294332 := selbergScaledBlock_step b6 h295
    have b8 : selbergScaledBlock 100000000 288 8 = 1294332 := selbergScaledBlock_step b7 h296
    have b9 : selbergScaledBlock 100000000 288 9 = 1294332 := selbergScaledBlock_step b8 h297
    have b10 : selbergScaledBlock 100000000 288 10 = 1294332 := selbergScaledBlock_step b9 h298
    have b11 : selbergScaledBlock 100000000 288 11 = 1673119 := selbergScaledBlock_step b10 h299
    have b12 : selbergScaledBlock 100000000 288 12 = 1673119 := selbergScaledBlock_step b11 h300
    have b13 : selbergScaledBlock 100000000 288 13 = 2069944 := selbergScaledBlock_step b12 h301
    have b14 : selbergScaledBlock 100000000 288 14 = 2069944 := selbergScaledBlock_step b13 h302
    have b15 : selbergScaledBlock 100000000 288 15 = 2569944 := selbergScaledBlock_step b14 h303
    have b16 : selbergScaledBlock 100000000 288 16 = 2569944 := selbergScaledBlock_step b15 h304
    have b17 : selbergScaledBlock 100000000 288 17 = 2986610 := selbergScaledBlock_step b16 h305
    have b18 : selbergScaledBlock 100000000 288 18 = 2986610 := selbergScaledBlock_step b17 h306
    have b19 : selbergScaledBlock 100000000 288 19 = 3313407 := selbergScaledBlock_step b18 h307
    have b20 : selbergScaledBlock 100000000 288 20 = 3313407 := selbergScaledBlock_step b19 h308
    have b21 : selbergScaledBlock 100000000 288 21 = 3803603 := selbergScaledBlock_step b20 h309
    have b22 : selbergScaledBlock 100000000 288 22 = 3803603 := selbergScaledBlock_step b21 h310
    have b23 : selbergScaledBlock 100000000 288 23 = 4126183 := selbergScaledBlock_step b22 h311
    have b24 : selbergScaledBlock 100000000 288 24 = 4126183 := selbergScaledBlock_step b23 h312
    have b25 : selbergScaledBlock 100000000 288 25 = 4446695 := selbergScaledBlock_step b24 h313
    have b26 : selbergScaledBlock 100000000 288 26 = 4446695 := selbergScaledBlock_step b25 h314
    have b27 : selbergScaledBlock 100000000 288 27 = 4446695 := selbergScaledBlock_step b26 h315
    have b28 : selbergScaledBlock 100000000 288 28 = 4446695 := selbergScaledBlock_step b27 h316
    have b29 : selbergScaledBlock 100000000 288 29 = 4763150 := selbergScaledBlock_step b28 h317
    have b30 : selbergScaledBlock 100000000 288 30 = 4763150 := selbergScaledBlock_step b29 h318
    have b31 : selbergScaledBlock 100000000 288 31 = 5120292 := selbergScaledBlock_step b30 h319
    have b32 : selbergScaledBlock 100000000 288 32 = 5120292 := selbergScaledBlock_step b31 h320
    exact b32
  ·
    have h321 : selbergScaledTerm 100000000 321 = 471698 := by
      rw [selbergScaledTerm_of_factors _ _ [3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h322 : selbergScaledTerm 100000000 322 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h323 : selbergScaledTerm 100000000 323 = 347222 := by
      rw [selbergScaledTerm_of_factors _ _ [17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h324 : selbergScaledTerm 100000000 324 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h325 : selbergScaledTerm 100000000 325 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h326 : selbergScaledTerm 100000000 326 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h327 : selbergScaledTerm 100000000 327 = 462962 := by
      rw [selbergScaledTerm_of_factors _ _ [3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h328 : selbergScaledTerm 100000000 328 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h329 : selbergScaledTerm 100000000 329 = 362318 := by
      rw [selbergScaledTerm_of_factors _ _ [7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h330 : selbergScaledTerm 100000000 330 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h331 : selbergScaledTerm 100000000 331 = 303030 := by
      rw [selbergScaledTerm_of_factors _ _ [331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h332 : selbergScaledTerm 100000000 332 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h333 : selbergScaledTerm 100000000 333 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h334 : selbergScaledTerm 100000000 334 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 320 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 320 1 = 471698 := selbergScaledBlock_step b0 h321
    have b2 : selbergScaledBlock 100000000 320 2 = 471698 := selbergScaledBlock_step b1 h322
    have b3 : selbergScaledBlock 100000000 320 3 = 818920 := selbergScaledBlock_step b2 h323
    have b4 : selbergScaledBlock 100000000 320 4 = 818920 := selbergScaledBlock_step b3 h324
    have b5 : selbergScaledBlock 100000000 320 5 = 818920 := selbergScaledBlock_step b4 h325
    have b6 : selbergScaledBlock 100000000 320 6 = 818920 := selbergScaledBlock_step b5 h326
    have b7 : selbergScaledBlock 100000000 320 7 = 1281882 := selbergScaledBlock_step b6 h327
    have b8 : selbergScaledBlock 100000000 320 8 = 1281882 := selbergScaledBlock_step b7 h328
    have b9 : selbergScaledBlock 100000000 320 9 = 1644200 := selbergScaledBlock_step b8 h329
    have b10 : selbergScaledBlock 100000000 320 10 = 1644200 := selbergScaledBlock_step b9 h330
    have b11 : selbergScaledBlock 100000000 320 11 = 1947230 := selbergScaledBlock_step b10 h331
    have b12 : selbergScaledBlock 100000000 320 12 = 1947230 := selbergScaledBlock_step b11 h332
    have b13 : selbergScaledBlock 100000000 320 13 = 1947230 := selbergScaledBlock_step b12 h333
    have b14 : selbergScaledBlock 100000000 320 14 = 1947230 := selbergScaledBlock_step b13 h334
    exact b14

end Subcubic.SelbergFinite
