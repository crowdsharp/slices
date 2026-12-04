import Subcubic.Wheel210UpsilonPrefixPart02

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_04 :
    wheelUpsilonUpperBlock 100000000 288 24 = 429256417 ∧
    wheelUpsilonUpperBlock 100000000 312 8 = 329845367 ∧
    wheelUpsilonUpperBlock 100000000 320 32 = 655354050 ∧
    wheelUpsilonUpperBlock 100000000 352 32 = 728263589 ∧
    wheelUpsilonUpperBlock 100000000 384 18 = 424247789 ∧
    wheelUpsilonUpperBlock 100000000 402 14 = 351601309 ∧
    wheelUpsilonUpperBlock 100000000 416 32 = 724003973 ∧
    wheelUpsilonUpperBlock 100000000 448 32 = 854314593 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h289 : wheelUpsilonUpperTerm 100000000 289 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h290 : wheelUpsilonUpperTerm 100000000 290 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h291 : wheelUpsilonUpperTerm 100000000 291 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h292 : wheelUpsilonUpperTerm 100000000 292 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h293 : wheelUpsilonUpperTerm 100000000 293 = 100684932 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h294 : wheelUpsilonUpperTerm 100000000 294 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h295 : wheelUpsilonUpperTerm 100000000 295 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h296 : wheelUpsilonUpperTerm 100000000 296 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h297 : wheelUpsilonUpperTerm 100000000 297 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h298 : wheelUpsilonUpperTerm 100000000 298 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h299 : wheelUpsilonUpperTerm 100000000 299 = 127272728 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h300 : wheelUpsilonUpperTerm 100000000 300 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h301 : wheelUpsilonUpperTerm 100000000 301 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h302 : wheelUpsilonUpperTerm 100000000 302 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h303 : wheelUpsilonUpperTerm 100000000 303 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h304 : wheelUpsilonUpperTerm 100000000 304 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h305 : wheelUpsilonUpperTerm 100000000 305 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h306 : wheelUpsilonUpperTerm 100000000 306 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h307 : wheelUpsilonUpperTerm 100000000 307 = 100653595 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h308 : wheelUpsilonUpperTerm 100000000 308 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h309 : wheelUpsilonUpperTerm 100000000 309 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h310 : wheelUpsilonUpperTerm 100000000 310 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h311 : wheelUpsilonUpperTerm 100000000 311 = 100645162 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h312 : wheelUpsilonUpperTerm 100000000 312 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 288 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 288 1 = 0 := wheelUpsilonUpperBlock_step b0 h289
    have b2 : wheelUpsilonUpperBlock 100000000 288 2 = 0 := wheelUpsilonUpperBlock_step b1 h290
    have b3 : wheelUpsilonUpperBlock 100000000 288 3 = 0 := wheelUpsilonUpperBlock_step b2 h291
    have b4 : wheelUpsilonUpperBlock 100000000 288 4 = 0 := wheelUpsilonUpperBlock_step b3 h292
    have b5 : wheelUpsilonUpperBlock 100000000 288 5 = 100684932 := wheelUpsilonUpperBlock_step b4 h293
    have b6 : wheelUpsilonUpperBlock 100000000 288 6 = 100684932 := wheelUpsilonUpperBlock_step b5 h294
    have b7 : wheelUpsilonUpperBlock 100000000 288 7 = 100684932 := wheelUpsilonUpperBlock_step b6 h295
    have b8 : wheelUpsilonUpperBlock 100000000 288 8 = 100684932 := wheelUpsilonUpperBlock_step b7 h296
    have b9 : wheelUpsilonUpperBlock 100000000 288 9 = 100684932 := wheelUpsilonUpperBlock_step b8 h297
    have b10 : wheelUpsilonUpperBlock 100000000 288 10 = 100684932 := wheelUpsilonUpperBlock_step b9 h298
    have b11 : wheelUpsilonUpperBlock 100000000 288 11 = 227957660 := wheelUpsilonUpperBlock_step b10 h299
    have b12 : wheelUpsilonUpperBlock 100000000 288 12 = 227957660 := wheelUpsilonUpperBlock_step b11 h300
    have b13 : wheelUpsilonUpperBlock 100000000 288 13 = 227957660 := wheelUpsilonUpperBlock_step b12 h301
    have b14 : wheelUpsilonUpperBlock 100000000 288 14 = 227957660 := wheelUpsilonUpperBlock_step b13 h302
    have b15 : wheelUpsilonUpperBlock 100000000 288 15 = 227957660 := wheelUpsilonUpperBlock_step b14 h303
    have b16 : wheelUpsilonUpperBlock 100000000 288 16 = 227957660 := wheelUpsilonUpperBlock_step b15 h304
    have b17 : wheelUpsilonUpperBlock 100000000 288 17 = 227957660 := wheelUpsilonUpperBlock_step b16 h305
    have b18 : wheelUpsilonUpperBlock 100000000 288 18 = 227957660 := wheelUpsilonUpperBlock_step b17 h306
    have b19 : wheelUpsilonUpperBlock 100000000 288 19 = 328611255 := wheelUpsilonUpperBlock_step b18 h307
    have b20 : wheelUpsilonUpperBlock 100000000 288 20 = 328611255 := wheelUpsilonUpperBlock_step b19 h308
    have b21 : wheelUpsilonUpperBlock 100000000 288 21 = 328611255 := wheelUpsilonUpperBlock_step b20 h309
    have b22 : wheelUpsilonUpperBlock 100000000 288 22 = 328611255 := wheelUpsilonUpperBlock_step b21 h310
    have b23 : wheelUpsilonUpperBlock 100000000 288 23 = 429256417 := wheelUpsilonUpperBlock_step b22 h311
    have b24 : wheelUpsilonUpperBlock 100000000 288 24 = 429256417 := wheelUpsilonUpperBlock_step b23 h312
    exact b24
  ·
    have h313 : wheelUpsilonUpperTerm 100000000 313 = 100641026 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h314 : wheelUpsilonUpperTerm 100000000 314 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h315 : wheelUpsilonUpperTerm 100000000 315 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h316 : wheelUpsilonUpperTerm 100000000 316 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h317 : wheelUpsilonUpperTerm 100000000 317 = 100632912 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h318 : wheelUpsilonUpperTerm 100000000 318 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h319 : wheelUpsilonUpperTerm 100000000 319 = 128571429 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h320 : wheelUpsilonUpperTerm 100000000 320 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 312 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 312 1 = 100641026 := wheelUpsilonUpperBlock_step b0 h313
    have b2 : wheelUpsilonUpperBlock 100000000 312 2 = 100641026 := wheelUpsilonUpperBlock_step b1 h314
    have b3 : wheelUpsilonUpperBlock 100000000 312 3 = 100641026 := wheelUpsilonUpperBlock_step b2 h315
    have b4 : wheelUpsilonUpperBlock 100000000 312 4 = 100641026 := wheelUpsilonUpperBlock_step b3 h316
    have b5 : wheelUpsilonUpperBlock 100000000 312 5 = 201273938 := wheelUpsilonUpperBlock_step b4 h317
    have b6 : wheelUpsilonUpperBlock 100000000 312 6 = 201273938 := wheelUpsilonUpperBlock_step b5 h318
    have b7 : wheelUpsilonUpperBlock 100000000 312 7 = 329845367 := wheelUpsilonUpperBlock_step b6 h319
    have b8 : wheelUpsilonUpperBlock 100000000 312 8 = 329845367 := wheelUpsilonUpperBlock_step b7 h320
    exact b8
  ·
    have h321 : wheelUpsilonUpperTerm 100000000 321 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h322 : wheelUpsilonUpperTerm 100000000 322 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h323 : wheelUpsilonUpperTerm 100000000 323 = 125000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h324 : wheelUpsilonUpperTerm 100000000 324 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h325 : wheelUpsilonUpperTerm 100000000 325 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h326 : wheelUpsilonUpperTerm 100000000 326 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h327 : wheelUpsilonUpperTerm 100000000 327 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h328 : wheelUpsilonUpperTerm 100000000 328 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h329 : wheelUpsilonUpperTerm 100000000 329 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h330 : wheelUpsilonUpperTerm 100000000 330 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h331 : wheelUpsilonUpperTerm 100000000 331 = 100606061 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h332 : wheelUpsilonUpperTerm 100000000 332 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h333 : wheelUpsilonUpperTerm 100000000 333 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h334 : wheelUpsilonUpperTerm 100000000 334 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h335 : wheelUpsilonUpperTerm 100000000 335 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h336 : wheelUpsilonUpperTerm 100000000 336 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h337 : wheelUpsilonUpperTerm 100000000 337 = 100595239 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h338 : wheelUpsilonUpperTerm 100000000 338 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h339 : wheelUpsilonUpperTerm 100000000 339 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h340 : wheelUpsilonUpperTerm 100000000 340 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h341 : wheelUpsilonUpperTerm 100000000 341 = 128000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h342 : wheelUpsilonUpperTerm 100000000 342 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h343 : wheelUpsilonUpperTerm 100000000 343 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h344 : wheelUpsilonUpperTerm 100000000 344 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h345 : wheelUpsilonUpperTerm 100000000 345 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h346 : wheelUpsilonUpperTerm 100000000 346 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h347 : wheelUpsilonUpperTerm 100000000 347 = 100578035 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h348 : wheelUpsilonUpperTerm 100000000 348 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h349 : wheelUpsilonUpperTerm 100000000 349 = 100574713 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h350 : wheelUpsilonUpperTerm 100000000 350 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h351 : wheelUpsilonUpperTerm 100000000 351 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h352 : wheelUpsilonUpperTerm 100000000 352 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 320 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 320 1 = 0 := wheelUpsilonUpperBlock_step b0 h321
    have b2 : wheelUpsilonUpperBlock 100000000 320 2 = 0 := wheelUpsilonUpperBlock_step b1 h322
    have b3 : wheelUpsilonUpperBlock 100000000 320 3 = 125000001 := wheelUpsilonUpperBlock_step b2 h323
    have b4 : wheelUpsilonUpperBlock 100000000 320 4 = 125000001 := wheelUpsilonUpperBlock_step b3 h324
    have b5 : wheelUpsilonUpperBlock 100000000 320 5 = 125000001 := wheelUpsilonUpperBlock_step b4 h325
    have b6 : wheelUpsilonUpperBlock 100000000 320 6 = 125000001 := wheelUpsilonUpperBlock_step b5 h326
    have b7 : wheelUpsilonUpperBlock 100000000 320 7 = 125000001 := wheelUpsilonUpperBlock_step b6 h327
    have b8 : wheelUpsilonUpperBlock 100000000 320 8 = 125000001 := wheelUpsilonUpperBlock_step b7 h328
    have b9 : wheelUpsilonUpperBlock 100000000 320 9 = 125000001 := wheelUpsilonUpperBlock_step b8 h329
    have b10 : wheelUpsilonUpperBlock 100000000 320 10 = 125000001 := wheelUpsilonUpperBlock_step b9 h330
    have b11 : wheelUpsilonUpperBlock 100000000 320 11 = 225606062 := wheelUpsilonUpperBlock_step b10 h331
    have b12 : wheelUpsilonUpperBlock 100000000 320 12 = 225606062 := wheelUpsilonUpperBlock_step b11 h332
    have b13 : wheelUpsilonUpperBlock 100000000 320 13 = 225606062 := wheelUpsilonUpperBlock_step b12 h333
    have b14 : wheelUpsilonUpperBlock 100000000 320 14 = 225606062 := wheelUpsilonUpperBlock_step b13 h334
    have b15 : wheelUpsilonUpperBlock 100000000 320 15 = 225606062 := wheelUpsilonUpperBlock_step b14 h335
    have b16 : wheelUpsilonUpperBlock 100000000 320 16 = 225606062 := wheelUpsilonUpperBlock_step b15 h336
    have b17 : wheelUpsilonUpperBlock 100000000 320 17 = 326201301 := wheelUpsilonUpperBlock_step b16 h337
    have b18 : wheelUpsilonUpperBlock 100000000 320 18 = 326201301 := wheelUpsilonUpperBlock_step b17 h338
    have b19 : wheelUpsilonUpperBlock 100000000 320 19 = 326201301 := wheelUpsilonUpperBlock_step b18 h339
    have b20 : wheelUpsilonUpperBlock 100000000 320 20 = 326201301 := wheelUpsilonUpperBlock_step b19 h340
    have b21 : wheelUpsilonUpperBlock 100000000 320 21 = 454201302 := wheelUpsilonUpperBlock_step b20 h341
    have b22 : wheelUpsilonUpperBlock 100000000 320 22 = 454201302 := wheelUpsilonUpperBlock_step b21 h342
    have b23 : wheelUpsilonUpperBlock 100000000 320 23 = 454201302 := wheelUpsilonUpperBlock_step b22 h343
    have b24 : wheelUpsilonUpperBlock 100000000 320 24 = 454201302 := wheelUpsilonUpperBlock_step b23 h344
    have b25 : wheelUpsilonUpperBlock 100000000 320 25 = 454201302 := wheelUpsilonUpperBlock_step b24 h345
    have b26 : wheelUpsilonUpperBlock 100000000 320 26 = 454201302 := wheelUpsilonUpperBlock_step b25 h346
    have b27 : wheelUpsilonUpperBlock 100000000 320 27 = 554779337 := wheelUpsilonUpperBlock_step b26 h347
    have b28 : wheelUpsilonUpperBlock 100000000 320 28 = 554779337 := wheelUpsilonUpperBlock_step b27 h348
    have b29 : wheelUpsilonUpperBlock 100000000 320 29 = 655354050 := wheelUpsilonUpperBlock_step b28 h349
    have b30 : wheelUpsilonUpperBlock 100000000 320 30 = 655354050 := wheelUpsilonUpperBlock_step b29 h350
    have b31 : wheelUpsilonUpperBlock 100000000 320 31 = 655354050 := wheelUpsilonUpperBlock_step b30 h351
    have b32 : wheelUpsilonUpperBlock 100000000 320 32 = 655354050 := wheelUpsilonUpperBlock_step b31 h352
    exact b32
  ·
    have h353 : wheelUpsilonUpperTerm 100000000 353 = 100568182 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h354 : wheelUpsilonUpperTerm 100000000 354 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h355 : wheelUpsilonUpperTerm 100000000 355 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h356 : wheelUpsilonUpperTerm 100000000 356 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h357 : wheelUpsilonUpperTerm 100000000 357 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h358 : wheelUpsilonUpperTerm 100000000 358 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h359 : wheelUpsilonUpperTerm 100000000 359 = 100558660 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h360 : wheelUpsilonUpperTerm 100000000 360 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h361 : wheelUpsilonUpperTerm 100000000 361 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h362 : wheelUpsilonUpperTerm 100000000 362 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h363 : wheelUpsilonUpperTerm 100000000 363 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h364 : wheelUpsilonUpperTerm 100000000 364 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h365 : wheelUpsilonUpperTerm 100000000 365 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h366 : wheelUpsilonUpperTerm 100000000 366 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h367 : wheelUpsilonUpperTerm 100000000 367 = 100546449 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h368 : wheelUpsilonUpperTerm 100000000 368 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h369 : wheelUpsilonUpperTerm 100000000 369 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h370 : wheelUpsilonUpperTerm 100000000 370 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h371 : wheelUpsilonUpperTerm 100000000 371 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h372 : wheelUpsilonUpperTerm 100000000 372 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h373 : wheelUpsilonUpperTerm 100000000 373 = 100537635 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h374 : wheelUpsilonUpperTerm 100000000 374 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h375 : wheelUpsilonUpperTerm 100000000 375 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h376 : wheelUpsilonUpperTerm 100000000 376 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h377 : wheelUpsilonUpperTerm 100000000 377 = 125000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h378 : wheelUpsilonUpperTerm 100000000 378 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h379 : wheelUpsilonUpperTerm 100000000 379 = 100529101 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h380 : wheelUpsilonUpperTerm 100000000 380 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h381 : wheelUpsilonUpperTerm 100000000 381 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h382 : wheelUpsilonUpperTerm 100000000 382 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h383 : wheelUpsilonUpperTerm 100000000 383 = 100523561 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h384 : wheelUpsilonUpperTerm 100000000 384 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 352 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 352 1 = 100568182 := wheelUpsilonUpperBlock_step b0 h353
    have b2 : wheelUpsilonUpperBlock 100000000 352 2 = 100568182 := wheelUpsilonUpperBlock_step b1 h354
    have b3 : wheelUpsilonUpperBlock 100000000 352 3 = 100568182 := wheelUpsilonUpperBlock_step b2 h355
    have b4 : wheelUpsilonUpperBlock 100000000 352 4 = 100568182 := wheelUpsilonUpperBlock_step b3 h356
    have b5 : wheelUpsilonUpperBlock 100000000 352 5 = 100568182 := wheelUpsilonUpperBlock_step b4 h357
    have b6 : wheelUpsilonUpperBlock 100000000 352 6 = 100568182 := wheelUpsilonUpperBlock_step b5 h358
    have b7 : wheelUpsilonUpperBlock 100000000 352 7 = 201126842 := wheelUpsilonUpperBlock_step b6 h359
    have b8 : wheelUpsilonUpperBlock 100000000 352 8 = 201126842 := wheelUpsilonUpperBlock_step b7 h360
    have b9 : wheelUpsilonUpperBlock 100000000 352 9 = 201126842 := wheelUpsilonUpperBlock_step b8 h361
    have b10 : wheelUpsilonUpperBlock 100000000 352 10 = 201126842 := wheelUpsilonUpperBlock_step b9 h362
    have b11 : wheelUpsilonUpperBlock 100000000 352 11 = 201126842 := wheelUpsilonUpperBlock_step b10 h363
    have b12 : wheelUpsilonUpperBlock 100000000 352 12 = 201126842 := wheelUpsilonUpperBlock_step b11 h364
    have b13 : wheelUpsilonUpperBlock 100000000 352 13 = 201126842 := wheelUpsilonUpperBlock_step b12 h365
    have b14 : wheelUpsilonUpperBlock 100000000 352 14 = 201126842 := wheelUpsilonUpperBlock_step b13 h366
    have b15 : wheelUpsilonUpperBlock 100000000 352 15 = 301673291 := wheelUpsilonUpperBlock_step b14 h367
    have b16 : wheelUpsilonUpperBlock 100000000 352 16 = 301673291 := wheelUpsilonUpperBlock_step b15 h368
    have b17 : wheelUpsilonUpperBlock 100000000 352 17 = 301673291 := wheelUpsilonUpperBlock_step b16 h369
    have b18 : wheelUpsilonUpperBlock 100000000 352 18 = 301673291 := wheelUpsilonUpperBlock_step b17 h370
    have b19 : wheelUpsilonUpperBlock 100000000 352 19 = 301673291 := wheelUpsilonUpperBlock_step b18 h371
    have b20 : wheelUpsilonUpperBlock 100000000 352 20 = 301673291 := wheelUpsilonUpperBlock_step b19 h372
    have b21 : wheelUpsilonUpperBlock 100000000 352 21 = 402210926 := wheelUpsilonUpperBlock_step b20 h373
    have b22 : wheelUpsilonUpperBlock 100000000 352 22 = 402210926 := wheelUpsilonUpperBlock_step b21 h374
    have b23 : wheelUpsilonUpperBlock 100000000 352 23 = 402210926 := wheelUpsilonUpperBlock_step b22 h375
    have b24 : wheelUpsilonUpperBlock 100000000 352 24 = 402210926 := wheelUpsilonUpperBlock_step b23 h376
    have b25 : wheelUpsilonUpperBlock 100000000 352 25 = 527210927 := wheelUpsilonUpperBlock_step b24 h377
    have b26 : wheelUpsilonUpperBlock 100000000 352 26 = 527210927 := wheelUpsilonUpperBlock_step b25 h378
    have b27 : wheelUpsilonUpperBlock 100000000 352 27 = 627740028 := wheelUpsilonUpperBlock_step b26 h379
    have b28 : wheelUpsilonUpperBlock 100000000 352 28 = 627740028 := wheelUpsilonUpperBlock_step b27 h380
    have b29 : wheelUpsilonUpperBlock 100000000 352 29 = 627740028 := wheelUpsilonUpperBlock_step b28 h381
    have b30 : wheelUpsilonUpperBlock 100000000 352 30 = 627740028 := wheelUpsilonUpperBlock_step b29 h382
    have b31 : wheelUpsilonUpperBlock 100000000 352 31 = 728263589 := wheelUpsilonUpperBlock_step b30 h383
    have b32 : wheelUpsilonUpperBlock 100000000 352 32 = 728263589 := wheelUpsilonUpperBlock_step b31 h384
    exact b32
  ·
    have h385 : wheelUpsilonUpperTerm 100000000 385 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h386 : wheelUpsilonUpperTerm 100000000 386 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h387 : wheelUpsilonUpperTerm 100000000 387 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h388 : wheelUpsilonUpperTerm 100000000 388 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h389 : wheelUpsilonUpperTerm 100000000 389 = 100515464 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h390 : wheelUpsilonUpperTerm 100000000 390 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h391 : wheelUpsilonUpperTerm 100000000 391 = 122727273 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h392 : wheelUpsilonUpperTerm 100000000 392 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h393 : wheelUpsilonUpperTerm 100000000 393 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h394 : wheelUpsilonUpperTerm 100000000 394 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h395 : wheelUpsilonUpperTerm 100000000 395 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h396 : wheelUpsilonUpperTerm 100000000 396 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h397 : wheelUpsilonUpperTerm 100000000 397 = 100505051 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h398 : wheelUpsilonUpperTerm 100000000 398 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h399 : wheelUpsilonUpperTerm 100000000 399 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h400 : wheelUpsilonUpperTerm 100000000 400 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h401 : wheelUpsilonUpperTerm 100000000 401 = 100500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h402 : wheelUpsilonUpperTerm 100000000 402 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 384 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 384 1 = 0 := wheelUpsilonUpperBlock_step b0 h385
    have b2 : wheelUpsilonUpperBlock 100000000 384 2 = 0 := wheelUpsilonUpperBlock_step b1 h386
    have b3 : wheelUpsilonUpperBlock 100000000 384 3 = 0 := wheelUpsilonUpperBlock_step b2 h387
    have b4 : wheelUpsilonUpperBlock 100000000 384 4 = 0 := wheelUpsilonUpperBlock_step b3 h388
    have b5 : wheelUpsilonUpperBlock 100000000 384 5 = 100515464 := wheelUpsilonUpperBlock_step b4 h389
    have b6 : wheelUpsilonUpperBlock 100000000 384 6 = 100515464 := wheelUpsilonUpperBlock_step b5 h390
    have b7 : wheelUpsilonUpperBlock 100000000 384 7 = 223242737 := wheelUpsilonUpperBlock_step b6 h391
    have b8 : wheelUpsilonUpperBlock 100000000 384 8 = 223242737 := wheelUpsilonUpperBlock_step b7 h392
    have b9 : wheelUpsilonUpperBlock 100000000 384 9 = 223242737 := wheelUpsilonUpperBlock_step b8 h393
    have b10 : wheelUpsilonUpperBlock 100000000 384 10 = 223242737 := wheelUpsilonUpperBlock_step b9 h394
    have b11 : wheelUpsilonUpperBlock 100000000 384 11 = 223242737 := wheelUpsilonUpperBlock_step b10 h395
    have b12 : wheelUpsilonUpperBlock 100000000 384 12 = 223242737 := wheelUpsilonUpperBlock_step b11 h396
    have b13 : wheelUpsilonUpperBlock 100000000 384 13 = 323747788 := wheelUpsilonUpperBlock_step b12 h397
    have b14 : wheelUpsilonUpperBlock 100000000 384 14 = 323747788 := wheelUpsilonUpperBlock_step b13 h398
    have b15 : wheelUpsilonUpperBlock 100000000 384 15 = 323747788 := wheelUpsilonUpperBlock_step b14 h399
    have b16 : wheelUpsilonUpperBlock 100000000 384 16 = 323747788 := wheelUpsilonUpperBlock_step b15 h400
    have b17 : wheelUpsilonUpperBlock 100000000 384 17 = 424247789 := wheelUpsilonUpperBlock_step b16 h401
    have b18 : wheelUpsilonUpperBlock 100000000 384 18 = 424247789 := wheelUpsilonUpperBlock_step b17 h402
    exact b18
  ·
    have h403 : wheelUpsilonUpperTerm 100000000 403 = 124444445 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h404 : wheelUpsilonUpperTerm 100000000 404 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h405 : wheelUpsilonUpperTerm 100000000 405 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h406 : wheelUpsilonUpperTerm 100000000 406 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h407 : wheelUpsilonUpperTerm 100000000 407 = 126666667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h408 : wheelUpsilonUpperTerm 100000000 408 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h409 : wheelUpsilonUpperTerm 100000000 409 = 100490197 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h410 : wheelUpsilonUpperTerm 100000000 410 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h411 : wheelUpsilonUpperTerm 100000000 411 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h412 : wheelUpsilonUpperTerm 100000000 412 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h413 : wheelUpsilonUpperTerm 100000000 413 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h414 : wheelUpsilonUpperTerm 100000000 414 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h415 : wheelUpsilonUpperTerm 100000000 415 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h416 : wheelUpsilonUpperTerm 100000000 416 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 402 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 402 1 = 124444445 := wheelUpsilonUpperBlock_step b0 h403
    have b2 : wheelUpsilonUpperBlock 100000000 402 2 = 124444445 := wheelUpsilonUpperBlock_step b1 h404
    have b3 : wheelUpsilonUpperBlock 100000000 402 3 = 124444445 := wheelUpsilonUpperBlock_step b2 h405
    have b4 : wheelUpsilonUpperBlock 100000000 402 4 = 124444445 := wheelUpsilonUpperBlock_step b3 h406
    have b5 : wheelUpsilonUpperBlock 100000000 402 5 = 251111112 := wheelUpsilonUpperBlock_step b4 h407
    have b6 : wheelUpsilonUpperBlock 100000000 402 6 = 251111112 := wheelUpsilonUpperBlock_step b5 h408
    have b7 : wheelUpsilonUpperBlock 100000000 402 7 = 351601309 := wheelUpsilonUpperBlock_step b6 h409
    have b8 : wheelUpsilonUpperBlock 100000000 402 8 = 351601309 := wheelUpsilonUpperBlock_step b7 h410
    have b9 : wheelUpsilonUpperBlock 100000000 402 9 = 351601309 := wheelUpsilonUpperBlock_step b8 h411
    have b10 : wheelUpsilonUpperBlock 100000000 402 10 = 351601309 := wheelUpsilonUpperBlock_step b9 h412
    have b11 : wheelUpsilonUpperBlock 100000000 402 11 = 351601309 := wheelUpsilonUpperBlock_step b10 h413
    have b12 : wheelUpsilonUpperBlock 100000000 402 12 = 351601309 := wheelUpsilonUpperBlock_step b11 h414
    have b13 : wheelUpsilonUpperBlock 100000000 402 13 = 351601309 := wheelUpsilonUpperBlock_step b12 h415
    have b14 : wheelUpsilonUpperBlock 100000000 402 14 = 351601309 := wheelUpsilonUpperBlock_step b13 h416
    exact b14
  ·
    have h417 : wheelUpsilonUpperTerm 100000000 417 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h418 : wheelUpsilonUpperTerm 100000000 418 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h419 : wheelUpsilonUpperTerm 100000000 419 = 100478469 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h420 : wheelUpsilonUpperTerm 100000000 420 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h421 : wheelUpsilonUpperTerm 100000000 421 = 100476191 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h422 : wheelUpsilonUpperTerm 100000000 422 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h423 : wheelUpsilonUpperTerm 100000000 423 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h424 : wheelUpsilonUpperTerm 100000000 424 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h425 : wheelUpsilonUpperTerm 100000000 425 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h426 : wheelUpsilonUpperTerm 100000000 426 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h427 : wheelUpsilonUpperTerm 100000000 427 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h428 : wheelUpsilonUpperTerm 100000000 428 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h429 : wheelUpsilonUpperTerm 100000000 429 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h430 : wheelUpsilonUpperTerm 100000000 430 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h431 : wheelUpsilonUpperTerm 100000000 431 = 100465117 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h432 : wheelUpsilonUpperTerm 100000000 432 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h433 : wheelUpsilonUpperTerm 100000000 433 = 100462963 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h434 : wheelUpsilonUpperTerm 100000000 434 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h435 : wheelUpsilonUpperTerm 100000000 435 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h436 : wheelUpsilonUpperTerm 100000000 436 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h437 : wheelUpsilonUpperTerm 100000000 437 = 121212122 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h438 : wheelUpsilonUpperTerm 100000000 438 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h439 : wheelUpsilonUpperTerm 100000000 439 = 100456622 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h440 : wheelUpsilonUpperTerm 100000000 440 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h441 : wheelUpsilonUpperTerm 100000000 441 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h442 : wheelUpsilonUpperTerm 100000000 442 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h443 : wheelUpsilonUpperTerm 100000000 443 = 100452489 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h444 : wheelUpsilonUpperTerm 100000000 444 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h445 : wheelUpsilonUpperTerm 100000000 445 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h446 : wheelUpsilonUpperTerm 100000000 446 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h447 : wheelUpsilonUpperTerm 100000000 447 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h448 : wheelUpsilonUpperTerm 100000000 448 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 416 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 416 1 = 0 := wheelUpsilonUpperBlock_step b0 h417
    have b2 : wheelUpsilonUpperBlock 100000000 416 2 = 0 := wheelUpsilonUpperBlock_step b1 h418
    have b3 : wheelUpsilonUpperBlock 100000000 416 3 = 100478469 := wheelUpsilonUpperBlock_step b2 h419
    have b4 : wheelUpsilonUpperBlock 100000000 416 4 = 100478469 := wheelUpsilonUpperBlock_step b3 h420
    have b5 : wheelUpsilonUpperBlock 100000000 416 5 = 200954660 := wheelUpsilonUpperBlock_step b4 h421
    have b6 : wheelUpsilonUpperBlock 100000000 416 6 = 200954660 := wheelUpsilonUpperBlock_step b5 h422
    have b7 : wheelUpsilonUpperBlock 100000000 416 7 = 200954660 := wheelUpsilonUpperBlock_step b6 h423
    have b8 : wheelUpsilonUpperBlock 100000000 416 8 = 200954660 := wheelUpsilonUpperBlock_step b7 h424
    have b9 : wheelUpsilonUpperBlock 100000000 416 9 = 200954660 := wheelUpsilonUpperBlock_step b8 h425
    have b10 : wheelUpsilonUpperBlock 100000000 416 10 = 200954660 := wheelUpsilonUpperBlock_step b9 h426
    have b11 : wheelUpsilonUpperBlock 100000000 416 11 = 200954660 := wheelUpsilonUpperBlock_step b10 h427
    have b12 : wheelUpsilonUpperBlock 100000000 416 12 = 200954660 := wheelUpsilonUpperBlock_step b11 h428
    have b13 : wheelUpsilonUpperBlock 100000000 416 13 = 200954660 := wheelUpsilonUpperBlock_step b12 h429
    have b14 : wheelUpsilonUpperBlock 100000000 416 14 = 200954660 := wheelUpsilonUpperBlock_step b13 h430
    have b15 : wheelUpsilonUpperBlock 100000000 416 15 = 301419777 := wheelUpsilonUpperBlock_step b14 h431
    have b16 : wheelUpsilonUpperBlock 100000000 416 16 = 301419777 := wheelUpsilonUpperBlock_step b15 h432
    have b17 : wheelUpsilonUpperBlock 100000000 416 17 = 401882740 := wheelUpsilonUpperBlock_step b16 h433
    have b18 : wheelUpsilonUpperBlock 100000000 416 18 = 401882740 := wheelUpsilonUpperBlock_step b17 h434
    have b19 : wheelUpsilonUpperBlock 100000000 416 19 = 401882740 := wheelUpsilonUpperBlock_step b18 h435
    have b20 : wheelUpsilonUpperBlock 100000000 416 20 = 401882740 := wheelUpsilonUpperBlock_step b19 h436
    have b21 : wheelUpsilonUpperBlock 100000000 416 21 = 523094862 := wheelUpsilonUpperBlock_step b20 h437
    have b22 : wheelUpsilonUpperBlock 100000000 416 22 = 523094862 := wheelUpsilonUpperBlock_step b21 h438
    have b23 : wheelUpsilonUpperBlock 100000000 416 23 = 623551484 := wheelUpsilonUpperBlock_step b22 h439
    have b24 : wheelUpsilonUpperBlock 100000000 416 24 = 623551484 := wheelUpsilonUpperBlock_step b23 h440
    have b25 : wheelUpsilonUpperBlock 100000000 416 25 = 623551484 := wheelUpsilonUpperBlock_step b24 h441
    have b26 : wheelUpsilonUpperBlock 100000000 416 26 = 623551484 := wheelUpsilonUpperBlock_step b25 h442
    have b27 : wheelUpsilonUpperBlock 100000000 416 27 = 724003973 := wheelUpsilonUpperBlock_step b26 h443
    have b28 : wheelUpsilonUpperBlock 100000000 416 28 = 724003973 := wheelUpsilonUpperBlock_step b27 h444
    have b29 : wheelUpsilonUpperBlock 100000000 416 29 = 724003973 := wheelUpsilonUpperBlock_step b28 h445
    have b30 : wheelUpsilonUpperBlock 100000000 416 30 = 724003973 := wheelUpsilonUpperBlock_step b29 h446
    have b31 : wheelUpsilonUpperBlock 100000000 416 31 = 724003973 := wheelUpsilonUpperBlock_step b30 h447
    have b32 : wheelUpsilonUpperBlock 100000000 416 32 = 724003973 := wheelUpsilonUpperBlock_step b31 h448
    exact b32
  ·
    have h449 : wheelUpsilonUpperTerm 100000000 449 = 100446429 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h450 : wheelUpsilonUpperTerm 100000000 450 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h451 : wheelUpsilonUpperTerm 100000000 451 = 126000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h452 : wheelUpsilonUpperTerm 100000000 452 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h453 : wheelUpsilonUpperTerm 100000000 453 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h454 : wheelUpsilonUpperTerm 100000000 454 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h455 : wheelUpsilonUpperTerm 100000000 455 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h456 : wheelUpsilonUpperTerm 100000000 456 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h457 : wheelUpsilonUpperTerm 100000000 457 = 100438597 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h458 : wheelUpsilonUpperTerm 100000000 458 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h459 : wheelUpsilonUpperTerm 100000000 459 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h460 : wheelUpsilonUpperTerm 100000000 460 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h461 : wheelUpsilonUpperTerm 100000000 461 = 100434783 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h462 : wheelUpsilonUpperTerm 100000000 462 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h463 : wheelUpsilonUpperTerm 100000000 463 = 100432901 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h464 : wheelUpsilonUpperTerm 100000000 464 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h465 : wheelUpsilonUpperTerm 100000000 465 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h466 : wheelUpsilonUpperTerm 100000000 466 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h467 : wheelUpsilonUpperTerm 100000000 467 = 100429185 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h468 : wheelUpsilonUpperTerm 100000000 468 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h469 : wheelUpsilonUpperTerm 100000000 469 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h470 : wheelUpsilonUpperTerm 100000000 470 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h471 : wheelUpsilonUpperTerm 100000000 471 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h472 : wheelUpsilonUpperTerm 100000000 472 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h473 : wheelUpsilonUpperTerm 100000000 473 = 125714286 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h474 : wheelUpsilonUpperTerm 100000000 474 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h475 : wheelUpsilonUpperTerm 100000000 475 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h476 : wheelUpsilonUpperTerm 100000000 476 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h477 : wheelUpsilonUpperTerm 100000000 477 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h478 : wheelUpsilonUpperTerm 100000000 478 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h479 : wheelUpsilonUpperTerm 100000000 479 = 100418411 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h480 : wheelUpsilonUpperTerm 100000000 480 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 448 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 448 1 = 100446429 := wheelUpsilonUpperBlock_step b0 h449
    have b2 : wheelUpsilonUpperBlock 100000000 448 2 = 100446429 := wheelUpsilonUpperBlock_step b1 h450
    have b3 : wheelUpsilonUpperBlock 100000000 448 3 = 226446430 := wheelUpsilonUpperBlock_step b2 h451
    have b4 : wheelUpsilonUpperBlock 100000000 448 4 = 226446430 := wheelUpsilonUpperBlock_step b3 h452
    have b5 : wheelUpsilonUpperBlock 100000000 448 5 = 226446430 := wheelUpsilonUpperBlock_step b4 h453
    have b6 : wheelUpsilonUpperBlock 100000000 448 6 = 226446430 := wheelUpsilonUpperBlock_step b5 h454
    have b7 : wheelUpsilonUpperBlock 100000000 448 7 = 226446430 := wheelUpsilonUpperBlock_step b6 h455
    have b8 : wheelUpsilonUpperBlock 100000000 448 8 = 226446430 := wheelUpsilonUpperBlock_step b7 h456
    have b9 : wheelUpsilonUpperBlock 100000000 448 9 = 326885027 := wheelUpsilonUpperBlock_step b8 h457
    have b10 : wheelUpsilonUpperBlock 100000000 448 10 = 326885027 := wheelUpsilonUpperBlock_step b9 h458
    have b11 : wheelUpsilonUpperBlock 100000000 448 11 = 326885027 := wheelUpsilonUpperBlock_step b10 h459
    have b12 : wheelUpsilonUpperBlock 100000000 448 12 = 326885027 := wheelUpsilonUpperBlock_step b11 h460
    have b13 : wheelUpsilonUpperBlock 100000000 448 13 = 427319810 := wheelUpsilonUpperBlock_step b12 h461
    have b14 : wheelUpsilonUpperBlock 100000000 448 14 = 427319810 := wheelUpsilonUpperBlock_step b13 h462
    have b15 : wheelUpsilonUpperBlock 100000000 448 15 = 527752711 := wheelUpsilonUpperBlock_step b14 h463
    have b16 : wheelUpsilonUpperBlock 100000000 448 16 = 527752711 := wheelUpsilonUpperBlock_step b15 h464
    have b17 : wheelUpsilonUpperBlock 100000000 448 17 = 527752711 := wheelUpsilonUpperBlock_step b16 h465
    have b18 : wheelUpsilonUpperBlock 100000000 448 18 = 527752711 := wheelUpsilonUpperBlock_step b17 h466
    have b19 : wheelUpsilonUpperBlock 100000000 448 19 = 628181896 := wheelUpsilonUpperBlock_step b18 h467
    have b20 : wheelUpsilonUpperBlock 100000000 448 20 = 628181896 := wheelUpsilonUpperBlock_step b19 h468
    have b21 : wheelUpsilonUpperBlock 100000000 448 21 = 628181896 := wheelUpsilonUpperBlock_step b20 h469
    have b22 : wheelUpsilonUpperBlock 100000000 448 22 = 628181896 := wheelUpsilonUpperBlock_step b21 h470
    have b23 : wheelUpsilonUpperBlock 100000000 448 23 = 628181896 := wheelUpsilonUpperBlock_step b22 h471
    have b24 : wheelUpsilonUpperBlock 100000000 448 24 = 628181896 := wheelUpsilonUpperBlock_step b23 h472
    have b25 : wheelUpsilonUpperBlock 100000000 448 25 = 753896182 := wheelUpsilonUpperBlock_step b24 h473
    have b26 : wheelUpsilonUpperBlock 100000000 448 26 = 753896182 := wheelUpsilonUpperBlock_step b25 h474
    have b27 : wheelUpsilonUpperBlock 100000000 448 27 = 753896182 := wheelUpsilonUpperBlock_step b26 h475
    have b28 : wheelUpsilonUpperBlock 100000000 448 28 = 753896182 := wheelUpsilonUpperBlock_step b27 h476
    have b29 : wheelUpsilonUpperBlock 100000000 448 29 = 753896182 := wheelUpsilonUpperBlock_step b28 h477
    have b30 : wheelUpsilonUpperBlock 100000000 448 30 = 753896182 := wheelUpsilonUpperBlock_step b29 h478
    have b31 : wheelUpsilonUpperBlock 100000000 448 31 = 854314593 := wheelUpsilonUpperBlock_step b30 h479
    have b32 : wheelUpsilonUpperBlock 100000000 448 32 = 854314593 := wheelUpsilonUpperBlock_step b31 h480
    exact b32

end Subcubic.Wheel210.UpsilonFinite
