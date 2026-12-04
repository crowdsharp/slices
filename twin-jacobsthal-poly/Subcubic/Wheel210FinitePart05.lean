import Subcubic.Wheel210FinitePart04

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_05 :
    wheelScaledBlock 100000000 222 22 = 2599391 ∧
    wheelScaledBlock 100000000 244 12 = 1317507 ∧
    wheelScaledBlock 100000000 256 28 = 2589877 ∧
    wheelScaledBlock 100000000 284 36 = 2364738 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h223 : wheelScaledTerm 100000000 223 = 450450 := by
      rw [wheelScaledTerm_of_factors _ _ [223] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h224 : wheelScaledTerm 100000000 224 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h225 : wheelScaledTerm 100000000 225 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h226 : wheelScaledTerm 100000000 226 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h227 : wheelScaledTerm 100000000 227 = 442477 := by
      rw [wheelScaledTerm_of_factors _ _ [227] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h228 : wheelScaledTerm 100000000 228 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h229 : wheelScaledTerm 100000000 229 = 438596 := by
      rw [wheelScaledTerm_of_factors _ _ [229] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h230 : wheelScaledTerm 100000000 230 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h231 : wheelScaledTerm 100000000 231 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h232 : wheelScaledTerm 100000000 232 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h233 : wheelScaledTerm 100000000 233 = 431034 := by
      rw [wheelScaledTerm_of_factors _ _ [233] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h234 : wheelScaledTerm 100000000 234 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h235 : wheelScaledTerm 100000000 235 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h236 : wheelScaledTerm 100000000 236 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h237 : wheelScaledTerm 100000000 237 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h238 : wheelScaledTerm 100000000 238 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h239 : wheelScaledTerm 100000000 239 = 420168 := by
      rw [wheelScaledTerm_of_factors _ _ [239] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h240 : wheelScaledTerm 100000000 240 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h241 : wheelScaledTerm 100000000 241 = 416666 := by
      rw [wheelScaledTerm_of_factors _ _ [241] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h242 : wheelScaledTerm 100000000 242 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h243 : wheelScaledTerm 100000000 243 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h244 : wheelScaledTerm 100000000 244 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 222 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 222 1 = 450450 := wheelScaledBlock_step b0 h223
    have b2 : wheelScaledBlock 100000000 222 2 = 450450 := wheelScaledBlock_step b1 h224
    have b3 : wheelScaledBlock 100000000 222 3 = 450450 := wheelScaledBlock_step b2 h225
    have b4 : wheelScaledBlock 100000000 222 4 = 450450 := wheelScaledBlock_step b3 h226
    have b5 : wheelScaledBlock 100000000 222 5 = 892927 := wheelScaledBlock_step b4 h227
    have b6 : wheelScaledBlock 100000000 222 6 = 892927 := wheelScaledBlock_step b5 h228
    have b7 : wheelScaledBlock 100000000 222 7 = 1331523 := wheelScaledBlock_step b6 h229
    have b8 : wheelScaledBlock 100000000 222 8 = 1331523 := wheelScaledBlock_step b7 h230
    have b9 : wheelScaledBlock 100000000 222 9 = 1331523 := wheelScaledBlock_step b8 h231
    have b10 : wheelScaledBlock 100000000 222 10 = 1331523 := wheelScaledBlock_step b9 h232
    have b11 : wheelScaledBlock 100000000 222 11 = 1762557 := wheelScaledBlock_step b10 h233
    have b12 : wheelScaledBlock 100000000 222 12 = 1762557 := wheelScaledBlock_step b11 h234
    have b13 : wheelScaledBlock 100000000 222 13 = 1762557 := wheelScaledBlock_step b12 h235
    have b14 : wheelScaledBlock 100000000 222 14 = 1762557 := wheelScaledBlock_step b13 h236
    have b15 : wheelScaledBlock 100000000 222 15 = 1762557 := wheelScaledBlock_step b14 h237
    have b16 : wheelScaledBlock 100000000 222 16 = 1762557 := wheelScaledBlock_step b15 h238
    have b17 : wheelScaledBlock 100000000 222 17 = 2182725 := wheelScaledBlock_step b16 h239
    have b18 : wheelScaledBlock 100000000 222 18 = 2182725 := wheelScaledBlock_step b17 h240
    have b19 : wheelScaledBlock 100000000 222 19 = 2599391 := wheelScaledBlock_step b18 h241
    have b20 : wheelScaledBlock 100000000 222 20 = 2599391 := wheelScaledBlock_step b19 h242
    have b21 : wheelScaledBlock 100000000 222 21 = 2599391 := wheelScaledBlock_step b20 h243
    have b22 : wheelScaledBlock 100000000 222 22 = 2599391 := wheelScaledBlock_step b21 h244
    exact b22
  ·
    have h245 : wheelScaledTerm 100000000 245 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h246 : wheelScaledTerm 100000000 246 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h247 : wheelScaledTerm 100000000 247 = 462962 := by
      rw [wheelScaledTerm_of_factors _ _ [13,19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h248 : wheelScaledTerm 100000000 248 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h249 : wheelScaledTerm 100000000 249 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h250 : wheelScaledTerm 100000000 250 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h251 : wheelScaledTerm 100000000 251 = 400000 := by
      rw [wheelScaledTerm_of_factors _ _ [251] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h252 : wheelScaledTerm 100000000 252 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h253 : wheelScaledTerm 100000000 253 = 454545 := by
      rw [wheelScaledTerm_of_factors _ _ [11,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h254 : wheelScaledTerm 100000000 254 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h255 : wheelScaledTerm 100000000 255 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h256 : wheelScaledTerm 100000000 256 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 244 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 244 1 = 0 := wheelScaledBlock_step b0 h245
    have b2 : wheelScaledBlock 100000000 244 2 = 0 := wheelScaledBlock_step b1 h246
    have b3 : wheelScaledBlock 100000000 244 3 = 462962 := wheelScaledBlock_step b2 h247
    have b4 : wheelScaledBlock 100000000 244 4 = 462962 := wheelScaledBlock_step b3 h248
    have b5 : wheelScaledBlock 100000000 244 5 = 462962 := wheelScaledBlock_step b4 h249
    have b6 : wheelScaledBlock 100000000 244 6 = 462962 := wheelScaledBlock_step b5 h250
    have b7 : wheelScaledBlock 100000000 244 7 = 862962 := wheelScaledBlock_step b6 h251
    have b8 : wheelScaledBlock 100000000 244 8 = 862962 := wheelScaledBlock_step b7 h252
    have b9 : wheelScaledBlock 100000000 244 9 = 1317507 := wheelScaledBlock_step b8 h253
    have b10 : wheelScaledBlock 100000000 244 10 = 1317507 := wheelScaledBlock_step b9 h254
    have b11 : wheelScaledBlock 100000000 244 11 = 1317507 := wheelScaledBlock_step b10 h255
    have b12 : wheelScaledBlock 100000000 244 12 = 1317507 := wheelScaledBlock_step b11 h256
    exact b12
  ·
    have h257 : wheelScaledTerm 100000000 257 = 390625 := by
      rw [wheelScaledTerm_of_factors _ _ [257] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h258 : wheelScaledTerm 100000000 258 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h259 : wheelScaledTerm 100000000 259 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h260 : wheelScaledTerm 100000000 260 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h261 : wheelScaledTerm 100000000 261 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h262 : wheelScaledTerm 100000000 262 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h263 : wheelScaledTerm 100000000 263 = 381679 := by
      rw [wheelScaledTerm_of_factors _ _ [263] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h264 : wheelScaledTerm 100000000 264 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h265 : wheelScaledTerm 100000000 265 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h266 : wheelScaledTerm 100000000 266 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h267 : wheelScaledTerm 100000000 267 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h268 : wheelScaledTerm 100000000 268 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h269 : wheelScaledTerm 100000000 269 = 373134 := by
      rw [wheelScaledTerm_of_factors _ _ [269] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h270 : wheelScaledTerm 100000000 270 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h271 : wheelScaledTerm 100000000 271 = 370370 := by
      rw [wheelScaledTerm_of_factors _ _ [271] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h272 : wheelScaledTerm 100000000 272 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h273 : wheelScaledTerm 100000000 273 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h274 : wheelScaledTerm 100000000 274 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h275 : wheelScaledTerm 100000000 275 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h276 : wheelScaledTerm 100000000 276 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h277 : wheelScaledTerm 100000000 277 = 362318 := by
      rw [wheelScaledTerm_of_factors _ _ [277] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h278 : wheelScaledTerm 100000000 278 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h279 : wheelScaledTerm 100000000 279 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h280 : wheelScaledTerm 100000000 280 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h281 : wheelScaledTerm 100000000 281 = 357142 := by
      rw [wheelScaledTerm_of_factors _ _ [281] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h282 : wheelScaledTerm 100000000 282 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h283 : wheelScaledTerm 100000000 283 = 354609 := by
      rw [wheelScaledTerm_of_factors _ _ [283] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h284 : wheelScaledTerm 100000000 284 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 256 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 256 1 = 390625 := wheelScaledBlock_step b0 h257
    have b2 : wheelScaledBlock 100000000 256 2 = 390625 := wheelScaledBlock_step b1 h258
    have b3 : wheelScaledBlock 100000000 256 3 = 390625 := wheelScaledBlock_step b2 h259
    have b4 : wheelScaledBlock 100000000 256 4 = 390625 := wheelScaledBlock_step b3 h260
    have b5 : wheelScaledBlock 100000000 256 5 = 390625 := wheelScaledBlock_step b4 h261
    have b6 : wheelScaledBlock 100000000 256 6 = 390625 := wheelScaledBlock_step b5 h262
    have b7 : wheelScaledBlock 100000000 256 7 = 772304 := wheelScaledBlock_step b6 h263
    have b8 : wheelScaledBlock 100000000 256 8 = 772304 := wheelScaledBlock_step b7 h264
    have b9 : wheelScaledBlock 100000000 256 9 = 772304 := wheelScaledBlock_step b8 h265
    have b10 : wheelScaledBlock 100000000 256 10 = 772304 := wheelScaledBlock_step b9 h266
    have b11 : wheelScaledBlock 100000000 256 11 = 772304 := wheelScaledBlock_step b10 h267
    have b12 : wheelScaledBlock 100000000 256 12 = 772304 := wheelScaledBlock_step b11 h268
    have b13 : wheelScaledBlock 100000000 256 13 = 1145438 := wheelScaledBlock_step b12 h269
    have b14 : wheelScaledBlock 100000000 256 14 = 1145438 := wheelScaledBlock_step b13 h270
    have b15 : wheelScaledBlock 100000000 256 15 = 1515808 := wheelScaledBlock_step b14 h271
    have b16 : wheelScaledBlock 100000000 256 16 = 1515808 := wheelScaledBlock_step b15 h272
    have b17 : wheelScaledBlock 100000000 256 17 = 1515808 := wheelScaledBlock_step b16 h273
    have b18 : wheelScaledBlock 100000000 256 18 = 1515808 := wheelScaledBlock_step b17 h274
    have b19 : wheelScaledBlock 100000000 256 19 = 1515808 := wheelScaledBlock_step b18 h275
    have b20 : wheelScaledBlock 100000000 256 20 = 1515808 := wheelScaledBlock_step b19 h276
    have b21 : wheelScaledBlock 100000000 256 21 = 1878126 := wheelScaledBlock_step b20 h277
    have b22 : wheelScaledBlock 100000000 256 22 = 1878126 := wheelScaledBlock_step b21 h278
    have b23 : wheelScaledBlock 100000000 256 23 = 1878126 := wheelScaledBlock_step b22 h279
    have b24 : wheelScaledBlock 100000000 256 24 = 1878126 := wheelScaledBlock_step b23 h280
    have b25 : wheelScaledBlock 100000000 256 25 = 2235268 := wheelScaledBlock_step b24 h281
    have b26 : wheelScaledBlock 100000000 256 26 = 2235268 := wheelScaledBlock_step b25 h282
    have b27 : wheelScaledBlock 100000000 256 27 = 2589877 := wheelScaledBlock_step b26 h283
    have b28 : wheelScaledBlock 100000000 256 28 = 2589877 := wheelScaledBlock_step b27 h284
    exact b28
  ·
    have h285 : wheelScaledTerm 100000000 285 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h286 : wheelScaledTerm 100000000 286 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h287 : wheelScaledTerm 100000000 287 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h288 : wheelScaledTerm 100000000 288 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h289 : wheelScaledTerm 100000000 289 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [17,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h290 : wheelScaledTerm 100000000 290 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h291 : wheelScaledTerm 100000000 291 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h292 : wheelScaledTerm 100000000 292 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h293 : wheelScaledTerm 100000000 293 = 342465 := by
      rw [wheelScaledTerm_of_factors _ _ [293] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h294 : wheelScaledTerm 100000000 294 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h295 : wheelScaledTerm 100000000 295 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h296 : wheelScaledTerm 100000000 296 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h297 : wheelScaledTerm 100000000 297 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h298 : wheelScaledTerm 100000000 298 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h299 : wheelScaledTerm 100000000 299 = 378787 := by
      rw [wheelScaledTerm_of_factors _ _ [13,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h300 : wheelScaledTerm 100000000 300 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h301 : wheelScaledTerm 100000000 301 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h302 : wheelScaledTerm 100000000 302 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h303 : wheelScaledTerm 100000000 303 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h304 : wheelScaledTerm 100000000 304 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h305 : wheelScaledTerm 100000000 305 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h306 : wheelScaledTerm 100000000 306 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h307 : wheelScaledTerm 100000000 307 = 326797 := by
      rw [wheelScaledTerm_of_factors _ _ [307] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h308 : wheelScaledTerm 100000000 308 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h309 : wheelScaledTerm 100000000 309 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h310 : wheelScaledTerm 100000000 310 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h311 : wheelScaledTerm 100000000 311 = 322580 := by
      rw [wheelScaledTerm_of_factors _ _ [311] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h312 : wheelScaledTerm 100000000 312 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h313 : wheelScaledTerm 100000000 313 = 320512 := by
      rw [wheelScaledTerm_of_factors _ _ [313] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h314 : wheelScaledTerm 100000000 314 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h315 : wheelScaledTerm 100000000 315 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h316 : wheelScaledTerm 100000000 316 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h317 : wheelScaledTerm 100000000 317 = 316455 := by
      rw [wheelScaledTerm_of_factors _ _ [317] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h318 : wheelScaledTerm 100000000 318 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h319 : wheelScaledTerm 100000000 319 = 357142 := by
      rw [wheelScaledTerm_of_factors _ _ [11,29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h320 : wheelScaledTerm 100000000 320 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 284 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 284 1 = 0 := wheelScaledBlock_step b0 h285
    have b2 : wheelScaledBlock 100000000 284 2 = 0 := wheelScaledBlock_step b1 h286
    have b3 : wheelScaledBlock 100000000 284 3 = 0 := wheelScaledBlock_step b2 h287
    have b4 : wheelScaledBlock 100000000 284 4 = 0 := wheelScaledBlock_step b3 h288
    have b5 : wheelScaledBlock 100000000 284 5 = 0 := wheelScaledBlock_step b4 h289
    have b6 : wheelScaledBlock 100000000 284 6 = 0 := wheelScaledBlock_step b5 h290
    have b7 : wheelScaledBlock 100000000 284 7 = 0 := wheelScaledBlock_step b6 h291
    have b8 : wheelScaledBlock 100000000 284 8 = 0 := wheelScaledBlock_step b7 h292
    have b9 : wheelScaledBlock 100000000 284 9 = 342465 := wheelScaledBlock_step b8 h293
    have b10 : wheelScaledBlock 100000000 284 10 = 342465 := wheelScaledBlock_step b9 h294
    have b11 : wheelScaledBlock 100000000 284 11 = 342465 := wheelScaledBlock_step b10 h295
    have b12 : wheelScaledBlock 100000000 284 12 = 342465 := wheelScaledBlock_step b11 h296
    have b13 : wheelScaledBlock 100000000 284 13 = 342465 := wheelScaledBlock_step b12 h297
    have b14 : wheelScaledBlock 100000000 284 14 = 342465 := wheelScaledBlock_step b13 h298
    have b15 : wheelScaledBlock 100000000 284 15 = 721252 := wheelScaledBlock_step b14 h299
    have b16 : wheelScaledBlock 100000000 284 16 = 721252 := wheelScaledBlock_step b15 h300
    have b17 : wheelScaledBlock 100000000 284 17 = 721252 := wheelScaledBlock_step b16 h301
    have b18 : wheelScaledBlock 100000000 284 18 = 721252 := wheelScaledBlock_step b17 h302
    have b19 : wheelScaledBlock 100000000 284 19 = 721252 := wheelScaledBlock_step b18 h303
    have b20 : wheelScaledBlock 100000000 284 20 = 721252 := wheelScaledBlock_step b19 h304
    have b21 : wheelScaledBlock 100000000 284 21 = 721252 := wheelScaledBlock_step b20 h305
    have b22 : wheelScaledBlock 100000000 284 22 = 721252 := wheelScaledBlock_step b21 h306
    have b23 : wheelScaledBlock 100000000 284 23 = 1048049 := wheelScaledBlock_step b22 h307
    have b24 : wheelScaledBlock 100000000 284 24 = 1048049 := wheelScaledBlock_step b23 h308
    have b25 : wheelScaledBlock 100000000 284 25 = 1048049 := wheelScaledBlock_step b24 h309
    have b26 : wheelScaledBlock 100000000 284 26 = 1048049 := wheelScaledBlock_step b25 h310
    have b27 : wheelScaledBlock 100000000 284 27 = 1370629 := wheelScaledBlock_step b26 h311
    have b28 : wheelScaledBlock 100000000 284 28 = 1370629 := wheelScaledBlock_step b27 h312
    have b29 : wheelScaledBlock 100000000 284 29 = 1691141 := wheelScaledBlock_step b28 h313
    have b30 : wheelScaledBlock 100000000 284 30 = 1691141 := wheelScaledBlock_step b29 h314
    have b31 : wheelScaledBlock 100000000 284 31 = 1691141 := wheelScaledBlock_step b30 h315
    have b32 : wheelScaledBlock 100000000 284 32 = 1691141 := wheelScaledBlock_step b31 h316
    have b33 : wheelScaledBlock 100000000 284 33 = 2007596 := wheelScaledBlock_step b32 h317
    have b34 : wheelScaledBlock 100000000 284 34 = 2007596 := wheelScaledBlock_step b33 h318
    have b35 : wheelScaledBlock 100000000 284 35 = 2364738 := wheelScaledBlock_step b34 h319
    have b36 : wheelScaledBlock 100000000 284 36 = 2364738 := wheelScaledBlock_step b35 h320
    exact b36

end Subcubic.Wheel210.Finite
