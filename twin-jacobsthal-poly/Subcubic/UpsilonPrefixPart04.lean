import Subcubic.UpsilonPrefixPart02

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_04 :
    upsilonUpperBlock 100000000 282 6 = 574042555 ∧
    upsilonUpperBlock 100000000 288 32 = 1821044976 ∧
    upsilonUpperBlock 100000000 320 32 = 1887351386 ∧
    upsilonUpperBlock 100000000 352 12 = 655412558 ∧
    upsilonUpperBlock 100000000 364 20 = 1022939557 ∧
    upsilonUpperBlock 100000000 384 32 = 2163599223 ∧
    upsilonUpperBlock 100000000 416 32 = 2022220669 ∧
    upsilonUpperBlock 100000000 448 16 = 963752712 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h283 : upsilonUpperTerm 100000000 283 = 100709220 := by
      rw [upsilonUpperTerm_of_factors _ _ [283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h284 : upsilonUpperTerm 100000000 284 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h285 : upsilonUpperTerm 100000000 285 = 333333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h286 : upsilonUpperTerm 100000000 286 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h287 : upsilonUpperTerm 100000000 287 = 140000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h288 : upsilonUpperTerm 100000000 288 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 282 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 282 1 = 100709220 := upsilonUpperBlock_step b0 h283
    have b2 : upsilonUpperBlock 100000000 282 2 = 100709220 := upsilonUpperBlock_step b1 h284
    have b3 : upsilonUpperBlock 100000000 282 3 = 434042554 := upsilonUpperBlock_step b2 h285
    have b4 : upsilonUpperBlock 100000000 282 4 = 434042554 := upsilonUpperBlock_step b3 h286
    have b5 : upsilonUpperBlock 100000000 282 5 = 574042555 := upsilonUpperBlock_step b4 h287
    have b6 : upsilonUpperBlock 100000000 282 6 = 574042555 := upsilonUpperBlock_step b5 h288
    exact b6
  ·
    have h289 : upsilonUpperTerm 100000000 289 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h290 : upsilonUpperTerm 100000000 290 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h291 : upsilonUpperTerm 100000000 291 = 204166667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h292 : upsilonUpperTerm 100000000 292 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h293 : upsilonUpperTerm 100000000 293 = 100684932 := by
      rw [upsilonUpperTerm_of_factors _ _ [293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h294 : upsilonUpperTerm 100000000 294 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h295 : upsilonUpperTerm 100000000 295 = 155172414 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h296 : upsilonUpperTerm 100000000 296 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h297 : upsilonUpperTerm 100000000 297 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h298 : upsilonUpperTerm 100000000 298 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h299 : upsilonUpperTerm 100000000 299 = 127272728 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h300 : upsilonUpperTerm 100000000 300 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h301 : upsilonUpperTerm 100000000 301 = 139682540 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h302 : upsilonUpperTerm 100000000 302 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h303 : upsilonUpperTerm 100000000 303 = 204000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h304 : upsilonUpperTerm 100000000 304 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h305 : upsilonUpperTerm 100000000 305 = 155000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h306 : upsilonUpperTerm 100000000 306 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h307 : upsilonUpperTerm 100000000 307 = 100653595 := by
      rw [upsilonUpperTerm_of_factors _ _ [307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h308 : upsilonUpperTerm 100000000 308 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h309 : upsilonUpperTerm 100000000 309 = 203921569 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h310 : upsilonUpperTerm 100000000 310 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h311 : upsilonUpperTerm 100000000 311 = 100645162 := by
      rw [upsilonUpperTerm_of_factors _ _ [311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h312 : upsilonUpperTerm 100000000 312 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h313 : upsilonUpperTerm 100000000 313 = 100641026 := by
      rw [upsilonUpperTerm_of_factors _ _ [313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h314 : upsilonUpperTerm 100000000 314 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h315 : upsilonUpperTerm 100000000 315 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h316 : upsilonUpperTerm 100000000 316 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h317 : upsilonUpperTerm 100000000 317 = 100632912 := by
      rw [upsilonUpperTerm_of_factors _ _ [317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h318 : upsilonUpperTerm 100000000 318 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h319 : upsilonUpperTerm 100000000 319 = 128571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h320 : upsilonUpperTerm 100000000 320 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 288 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 288 1 = 0 := upsilonUpperBlock_step b0 h289
    have b2 : upsilonUpperBlock 100000000 288 2 = 0 := upsilonUpperBlock_step b1 h290
    have b3 : upsilonUpperBlock 100000000 288 3 = 204166667 := upsilonUpperBlock_step b2 h291
    have b4 : upsilonUpperBlock 100000000 288 4 = 204166667 := upsilonUpperBlock_step b3 h292
    have b5 : upsilonUpperBlock 100000000 288 5 = 304851599 := upsilonUpperBlock_step b4 h293
    have b6 : upsilonUpperBlock 100000000 288 6 = 304851599 := upsilonUpperBlock_step b5 h294
    have b7 : upsilonUpperBlock 100000000 288 7 = 460024013 := upsilonUpperBlock_step b6 h295
    have b8 : upsilonUpperBlock 100000000 288 8 = 460024013 := upsilonUpperBlock_step b7 h296
    have b9 : upsilonUpperBlock 100000000 288 9 = 460024013 := upsilonUpperBlock_step b8 h297
    have b10 : upsilonUpperBlock 100000000 288 10 = 460024013 := upsilonUpperBlock_step b9 h298
    have b11 : upsilonUpperBlock 100000000 288 11 = 587296741 := upsilonUpperBlock_step b10 h299
    have b12 : upsilonUpperBlock 100000000 288 12 = 587296741 := upsilonUpperBlock_step b11 h300
    have b13 : upsilonUpperBlock 100000000 288 13 = 726979281 := upsilonUpperBlock_step b12 h301
    have b14 : upsilonUpperBlock 100000000 288 14 = 726979281 := upsilonUpperBlock_step b13 h302
    have b15 : upsilonUpperBlock 100000000 288 15 = 930979282 := upsilonUpperBlock_step b14 h303
    have b16 : upsilonUpperBlock 100000000 288 16 = 930979282 := upsilonUpperBlock_step b15 h304
    have b17 : upsilonUpperBlock 100000000 288 17 = 1085979283 := upsilonUpperBlock_step b16 h305
    have b18 : upsilonUpperBlock 100000000 288 18 = 1085979283 := upsilonUpperBlock_step b17 h306
    have b19 : upsilonUpperBlock 100000000 288 19 = 1186632878 := upsilonUpperBlock_step b18 h307
    have b20 : upsilonUpperBlock 100000000 288 20 = 1186632878 := upsilonUpperBlock_step b19 h308
    have b21 : upsilonUpperBlock 100000000 288 21 = 1390554447 := upsilonUpperBlock_step b20 h309
    have b22 : upsilonUpperBlock 100000000 288 22 = 1390554447 := upsilonUpperBlock_step b21 h310
    have b23 : upsilonUpperBlock 100000000 288 23 = 1491199609 := upsilonUpperBlock_step b22 h311
    have b24 : upsilonUpperBlock 100000000 288 24 = 1491199609 := upsilonUpperBlock_step b23 h312
    have b25 : upsilonUpperBlock 100000000 288 25 = 1591840635 := upsilonUpperBlock_step b24 h313
    have b26 : upsilonUpperBlock 100000000 288 26 = 1591840635 := upsilonUpperBlock_step b25 h314
    have b27 : upsilonUpperBlock 100000000 288 27 = 1591840635 := upsilonUpperBlock_step b26 h315
    have b28 : upsilonUpperBlock 100000000 288 28 = 1591840635 := upsilonUpperBlock_step b27 h316
    have b29 : upsilonUpperBlock 100000000 288 29 = 1692473547 := upsilonUpperBlock_step b28 h317
    have b30 : upsilonUpperBlock 100000000 288 30 = 1692473547 := upsilonUpperBlock_step b29 h318
    have b31 : upsilonUpperBlock 100000000 288 31 = 1821044976 := upsilonUpperBlock_step b30 h319
    have b32 : upsilonUpperBlock 100000000 288 32 = 1821044976 := upsilonUpperBlock_step b31 h320
    exact b32
  ·
    have h321 : upsilonUpperTerm 100000000 321 = 203773585 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h322 : upsilonUpperTerm 100000000 322 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h323 : upsilonUpperTerm 100000000 323 = 125000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h324 : upsilonUpperTerm 100000000 324 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h325 : upsilonUpperTerm 100000000 325 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h326 : upsilonUpperTerm 100000000 326 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h327 : upsilonUpperTerm 100000000 327 = 203703704 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h328 : upsilonUpperTerm 100000000 328 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h329 : upsilonUpperTerm 100000000 329 = 139130435 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h330 : upsilonUpperTerm 100000000 330 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h331 : upsilonUpperTerm 100000000 331 = 100606061 := by
      rw [upsilonUpperTerm_of_factors _ _ [331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h332 : upsilonUpperTerm 100000000 332 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h333 : upsilonUpperTerm 100000000 333 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h334 : upsilonUpperTerm 100000000 334 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h335 : upsilonUpperTerm 100000000 335 = 154545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h336 : upsilonUpperTerm 100000000 336 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h337 : upsilonUpperTerm 100000000 337 = 100595239 := by
      rw [upsilonUpperTerm_of_factors _ _ [337] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h338 : upsilonUpperTerm 100000000 338 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h339 : upsilonUpperTerm 100000000 339 = 203571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h340 : upsilonUpperTerm 100000000 340 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h341 : upsilonUpperTerm 100000000 341 = 128000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h342 : upsilonUpperTerm 100000000 342 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h343 : upsilonUpperTerm 100000000 343 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h344 : upsilonUpperTerm 100000000 344 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h345 : upsilonUpperTerm 100000000 345 = 327272728 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h346 : upsilonUpperTerm 100000000 346 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h347 : upsilonUpperTerm 100000000 347 = 100578035 := by
      rw [upsilonUpperTerm_of_factors _ _ [347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h348 : upsilonUpperTerm 100000000 348 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h349 : upsilonUpperTerm 100000000 349 = 100574713 := by
      rw [upsilonUpperTerm_of_factors _ _ [349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h350 : upsilonUpperTerm 100000000 350 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h351 : upsilonUpperTerm 100000000 351 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h352 : upsilonUpperTerm 100000000 352 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 320 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 320 1 = 203773585 := upsilonUpperBlock_step b0 h321
    have b2 : upsilonUpperBlock 100000000 320 2 = 203773585 := upsilonUpperBlock_step b1 h322
    have b3 : upsilonUpperBlock 100000000 320 3 = 328773586 := upsilonUpperBlock_step b2 h323
    have b4 : upsilonUpperBlock 100000000 320 4 = 328773586 := upsilonUpperBlock_step b3 h324
    have b5 : upsilonUpperBlock 100000000 320 5 = 328773586 := upsilonUpperBlock_step b4 h325
    have b6 : upsilonUpperBlock 100000000 320 6 = 328773586 := upsilonUpperBlock_step b5 h326
    have b7 : upsilonUpperBlock 100000000 320 7 = 532477290 := upsilonUpperBlock_step b6 h327
    have b8 : upsilonUpperBlock 100000000 320 8 = 532477290 := upsilonUpperBlock_step b7 h328
    have b9 : upsilonUpperBlock 100000000 320 9 = 671607725 := upsilonUpperBlock_step b8 h329
    have b10 : upsilonUpperBlock 100000000 320 10 = 671607725 := upsilonUpperBlock_step b9 h330
    have b11 : upsilonUpperBlock 100000000 320 11 = 772213786 := upsilonUpperBlock_step b10 h331
    have b12 : upsilonUpperBlock 100000000 320 12 = 772213786 := upsilonUpperBlock_step b11 h332
    have b13 : upsilonUpperBlock 100000000 320 13 = 772213786 := upsilonUpperBlock_step b12 h333
    have b14 : upsilonUpperBlock 100000000 320 14 = 772213786 := upsilonUpperBlock_step b13 h334
    have b15 : upsilonUpperBlock 100000000 320 15 = 926759241 := upsilonUpperBlock_step b14 h335
    have b16 : upsilonUpperBlock 100000000 320 16 = 926759241 := upsilonUpperBlock_step b15 h336
    have b17 : upsilonUpperBlock 100000000 320 17 = 1027354480 := upsilonUpperBlock_step b16 h337
    have b18 : upsilonUpperBlock 100000000 320 18 = 1027354480 := upsilonUpperBlock_step b17 h338
    have b19 : upsilonUpperBlock 100000000 320 19 = 1230925909 := upsilonUpperBlock_step b18 h339
    have b20 : upsilonUpperBlock 100000000 320 20 = 1230925909 := upsilonUpperBlock_step b19 h340
    have b21 : upsilonUpperBlock 100000000 320 21 = 1358925910 := upsilonUpperBlock_step b20 h341
    have b22 : upsilonUpperBlock 100000000 320 22 = 1358925910 := upsilonUpperBlock_step b21 h342
    have b23 : upsilonUpperBlock 100000000 320 23 = 1358925910 := upsilonUpperBlock_step b22 h343
    have b24 : upsilonUpperBlock 100000000 320 24 = 1358925910 := upsilonUpperBlock_step b23 h344
    have b25 : upsilonUpperBlock 100000000 320 25 = 1686198638 := upsilonUpperBlock_step b24 h345
    have b26 : upsilonUpperBlock 100000000 320 26 = 1686198638 := upsilonUpperBlock_step b25 h346
    have b27 : upsilonUpperBlock 100000000 320 27 = 1786776673 := upsilonUpperBlock_step b26 h347
    have b28 : upsilonUpperBlock 100000000 320 28 = 1786776673 := upsilonUpperBlock_step b27 h348
    have b29 : upsilonUpperBlock 100000000 320 29 = 1887351386 := upsilonUpperBlock_step b28 h349
    have b30 : upsilonUpperBlock 100000000 320 30 = 1887351386 := upsilonUpperBlock_step b29 h350
    have b31 : upsilonUpperBlock 100000000 320 31 = 1887351386 := upsilonUpperBlock_step b30 h351
    have b32 : upsilonUpperBlock 100000000 320 32 = 1887351386 := upsilonUpperBlock_step b31 h352
    exact b32
  ·
    have h353 : upsilonUpperTerm 100000000 353 = 100568182 := by
      rw [upsilonUpperTerm_of_factors _ _ [353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h354 : upsilonUpperTerm 100000000 354 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h355 : upsilonUpperTerm 100000000 355 = 154285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h356 : upsilonUpperTerm 100000000 356 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h357 : upsilonUpperTerm 100000000 357 = 300000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h358 : upsilonUpperTerm 100000000 358 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h359 : upsilonUpperTerm 100000000 359 = 100558660 := by
      rw [upsilonUpperTerm_of_factors _ _ [359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h360 : upsilonUpperTerm 100000000 360 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h361 : upsilonUpperTerm 100000000 361 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h362 : upsilonUpperTerm 100000000 362 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h363 : upsilonUpperTerm 100000000 363 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h364 : upsilonUpperTerm 100000000 364 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 352 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 352 1 = 100568182 := upsilonUpperBlock_step b0 h353
    have b2 : upsilonUpperBlock 100000000 352 2 = 100568182 := upsilonUpperBlock_step b1 h354
    have b3 : upsilonUpperBlock 100000000 352 3 = 254853897 := upsilonUpperBlock_step b2 h355
    have b4 : upsilonUpperBlock 100000000 352 4 = 254853897 := upsilonUpperBlock_step b3 h356
    have b5 : upsilonUpperBlock 100000000 352 5 = 554853898 := upsilonUpperBlock_step b4 h357
    have b6 : upsilonUpperBlock 100000000 352 6 = 554853898 := upsilonUpperBlock_step b5 h358
    have b7 : upsilonUpperBlock 100000000 352 7 = 655412558 := upsilonUpperBlock_step b6 h359
    have b8 : upsilonUpperBlock 100000000 352 8 = 655412558 := upsilonUpperBlock_step b7 h360
    have b9 : upsilonUpperBlock 100000000 352 9 = 655412558 := upsilonUpperBlock_step b8 h361
    have b10 : upsilonUpperBlock 100000000 352 10 = 655412558 := upsilonUpperBlock_step b9 h362
    have b11 : upsilonUpperBlock 100000000 352 11 = 655412558 := upsilonUpperBlock_step b10 h363
    have b12 : upsilonUpperBlock 100000000 352 12 = 655412558 := upsilonUpperBlock_step b11 h364
    exact b12
  ·
    have h365 : upsilonUpperTerm 100000000 365 = 154166667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h366 : upsilonUpperTerm 100000000 366 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h367 : upsilonUpperTerm 100000000 367 = 100546449 := by
      rw [upsilonUpperTerm_of_factors _ _ [367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h368 : upsilonUpperTerm 100000000 368 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h369 : upsilonUpperTerm 100000000 369 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h370 : upsilonUpperTerm 100000000 370 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h371 : upsilonUpperTerm 100000000 371 = 138461539 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h372 : upsilonUpperTerm 100000000 372 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h373 : upsilonUpperTerm 100000000 373 = 100537635 := by
      rw [upsilonUpperTerm_of_factors _ _ [373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h374 : upsilonUpperTerm 100000000 374 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h375 : upsilonUpperTerm 100000000 375 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h376 : upsilonUpperTerm 100000000 376 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h377 : upsilonUpperTerm 100000000 377 = 125000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h378 : upsilonUpperTerm 100000000 378 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h379 : upsilonUpperTerm 100000000 379 = 100529101 := by
      rw [upsilonUpperTerm_of_factors _ _ [379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h380 : upsilonUpperTerm 100000000 380 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h381 : upsilonUpperTerm 100000000 381 = 203174604 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h382 : upsilonUpperTerm 100000000 382 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h383 : upsilonUpperTerm 100000000 383 = 100523561 := by
      rw [upsilonUpperTerm_of_factors _ _ [383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h384 : upsilonUpperTerm 100000000 384 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 364 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 364 1 = 154166667 := upsilonUpperBlock_step b0 h365
    have b2 : upsilonUpperBlock 100000000 364 2 = 154166667 := upsilonUpperBlock_step b1 h366
    have b3 : upsilonUpperBlock 100000000 364 3 = 254713116 := upsilonUpperBlock_step b2 h367
    have b4 : upsilonUpperBlock 100000000 364 4 = 254713116 := upsilonUpperBlock_step b3 h368
    have b5 : upsilonUpperBlock 100000000 364 5 = 254713116 := upsilonUpperBlock_step b4 h369
    have b6 : upsilonUpperBlock 100000000 364 6 = 254713116 := upsilonUpperBlock_step b5 h370
    have b7 : upsilonUpperBlock 100000000 364 7 = 393174655 := upsilonUpperBlock_step b6 h371
    have b8 : upsilonUpperBlock 100000000 364 8 = 393174655 := upsilonUpperBlock_step b7 h372
    have b9 : upsilonUpperBlock 100000000 364 9 = 493712290 := upsilonUpperBlock_step b8 h373
    have b10 : upsilonUpperBlock 100000000 364 10 = 493712290 := upsilonUpperBlock_step b9 h374
    have b11 : upsilonUpperBlock 100000000 364 11 = 493712290 := upsilonUpperBlock_step b10 h375
    have b12 : upsilonUpperBlock 100000000 364 12 = 493712290 := upsilonUpperBlock_step b11 h376
    have b13 : upsilonUpperBlock 100000000 364 13 = 618712291 := upsilonUpperBlock_step b12 h377
    have b14 : upsilonUpperBlock 100000000 364 14 = 618712291 := upsilonUpperBlock_step b13 h378
    have b15 : upsilonUpperBlock 100000000 364 15 = 719241392 := upsilonUpperBlock_step b14 h379
    have b16 : upsilonUpperBlock 100000000 364 16 = 719241392 := upsilonUpperBlock_step b15 h380
    have b17 : upsilonUpperBlock 100000000 364 17 = 922415996 := upsilonUpperBlock_step b16 h381
    have b18 : upsilonUpperBlock 100000000 364 18 = 922415996 := upsilonUpperBlock_step b17 h382
    have b19 : upsilonUpperBlock 100000000 364 19 = 1022939557 := upsilonUpperBlock_step b18 h383
    have b20 : upsilonUpperBlock 100000000 364 20 = 1022939557 := upsilonUpperBlock_step b19 h384
    exact b20
  ·
    have h385 : upsilonUpperTerm 100000000 385 = 240000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h386 : upsilonUpperTerm 100000000 386 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h387 : upsilonUpperTerm 100000000 387 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h388 : upsilonUpperTerm 100000000 388 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h389 : upsilonUpperTerm 100000000 389 = 100515464 := by
      rw [upsilonUpperTerm_of_factors _ _ [389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h390 : upsilonUpperTerm 100000000 390 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h391 : upsilonUpperTerm 100000000 391 = 122727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h392 : upsilonUpperTerm 100000000 392 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h393 : upsilonUpperTerm 100000000 393 = 203076924 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h394 : upsilonUpperTerm 100000000 394 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h395 : upsilonUpperTerm 100000000 395 = 153846154 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h396 : upsilonUpperTerm 100000000 396 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h397 : upsilonUpperTerm 100000000 397 = 100505051 := by
      rw [upsilonUpperTerm_of_factors _ _ [397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h398 : upsilonUpperTerm 100000000 398 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h399 : upsilonUpperTerm 100000000 399 = 296296297 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h400 : upsilonUpperTerm 100000000 400 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h401 : upsilonUpperTerm 100000000 401 = 100500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h402 : upsilonUpperTerm 100000000 402 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h403 : upsilonUpperTerm 100000000 403 = 124444445 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h404 : upsilonUpperTerm 100000000 404 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h405 : upsilonUpperTerm 100000000 405 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h406 : upsilonUpperTerm 100000000 406 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h407 : upsilonUpperTerm 100000000 407 = 126666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h408 : upsilonUpperTerm 100000000 408 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h409 : upsilonUpperTerm 100000000 409 = 100490197 := by
      rw [upsilonUpperTerm_of_factors _ _ [409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h410 : upsilonUpperTerm 100000000 410 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h411 : upsilonUpperTerm 100000000 411 = 202941177 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h412 : upsilonUpperTerm 100000000 412 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h413 : upsilonUpperTerm 100000000 413 = 137931035 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h414 : upsilonUpperTerm 100000000 414 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h415 : upsilonUpperTerm 100000000 415 = 153658537 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h416 : upsilonUpperTerm 100000000 416 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 384 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 384 1 = 240000001 := upsilonUpperBlock_step b0 h385
    have b2 : upsilonUpperBlock 100000000 384 2 = 240000001 := upsilonUpperBlock_step b1 h386
    have b3 : upsilonUpperBlock 100000000 384 3 = 240000001 := upsilonUpperBlock_step b2 h387
    have b4 : upsilonUpperBlock 100000000 384 4 = 240000001 := upsilonUpperBlock_step b3 h388
    have b5 : upsilonUpperBlock 100000000 384 5 = 340515465 := upsilonUpperBlock_step b4 h389
    have b6 : upsilonUpperBlock 100000000 384 6 = 340515465 := upsilonUpperBlock_step b5 h390
    have b7 : upsilonUpperBlock 100000000 384 7 = 463242738 := upsilonUpperBlock_step b6 h391
    have b8 : upsilonUpperBlock 100000000 384 8 = 463242738 := upsilonUpperBlock_step b7 h392
    have b9 : upsilonUpperBlock 100000000 384 9 = 666319662 := upsilonUpperBlock_step b8 h393
    have b10 : upsilonUpperBlock 100000000 384 10 = 666319662 := upsilonUpperBlock_step b9 h394
    have b11 : upsilonUpperBlock 100000000 384 11 = 820165816 := upsilonUpperBlock_step b10 h395
    have b12 : upsilonUpperBlock 100000000 384 12 = 820165816 := upsilonUpperBlock_step b11 h396
    have b13 : upsilonUpperBlock 100000000 384 13 = 920670867 := upsilonUpperBlock_step b12 h397
    have b14 : upsilonUpperBlock 100000000 384 14 = 920670867 := upsilonUpperBlock_step b13 h398
    have b15 : upsilonUpperBlock 100000000 384 15 = 1216967164 := upsilonUpperBlock_step b14 h399
    have b16 : upsilonUpperBlock 100000000 384 16 = 1216967164 := upsilonUpperBlock_step b15 h400
    have b17 : upsilonUpperBlock 100000000 384 17 = 1317467165 := upsilonUpperBlock_step b16 h401
    have b18 : upsilonUpperBlock 100000000 384 18 = 1317467165 := upsilonUpperBlock_step b17 h402
    have b19 : upsilonUpperBlock 100000000 384 19 = 1441911610 := upsilonUpperBlock_step b18 h403
    have b20 : upsilonUpperBlock 100000000 384 20 = 1441911610 := upsilonUpperBlock_step b19 h404
    have b21 : upsilonUpperBlock 100000000 384 21 = 1441911610 := upsilonUpperBlock_step b20 h405
    have b22 : upsilonUpperBlock 100000000 384 22 = 1441911610 := upsilonUpperBlock_step b21 h406
    have b23 : upsilonUpperBlock 100000000 384 23 = 1568578277 := upsilonUpperBlock_step b22 h407
    have b24 : upsilonUpperBlock 100000000 384 24 = 1568578277 := upsilonUpperBlock_step b23 h408
    have b25 : upsilonUpperBlock 100000000 384 25 = 1669068474 := upsilonUpperBlock_step b24 h409
    have b26 : upsilonUpperBlock 100000000 384 26 = 1669068474 := upsilonUpperBlock_step b25 h410
    have b27 : upsilonUpperBlock 100000000 384 27 = 1872009651 := upsilonUpperBlock_step b26 h411
    have b28 : upsilonUpperBlock 100000000 384 28 = 1872009651 := upsilonUpperBlock_step b27 h412
    have b29 : upsilonUpperBlock 100000000 384 29 = 2009940686 := upsilonUpperBlock_step b28 h413
    have b30 : upsilonUpperBlock 100000000 384 30 = 2009940686 := upsilonUpperBlock_step b29 h414
    have b31 : upsilonUpperBlock 100000000 384 31 = 2163599223 := upsilonUpperBlock_step b30 h415
    have b32 : upsilonUpperBlock 100000000 384 32 = 2163599223 := upsilonUpperBlock_step b31 h416
    exact b32
  ·
    have h417 : upsilonUpperTerm 100000000 417 = 202898551 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h418 : upsilonUpperTerm 100000000 418 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h419 : upsilonUpperTerm 100000000 419 = 100478469 := by
      rw [upsilonUpperTerm_of_factors _ _ [419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h420 : upsilonUpperTerm 100000000 420 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h421 : upsilonUpperTerm 100000000 421 = 100476191 := by
      rw [upsilonUpperTerm_of_factors _ _ [421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h422 : upsilonUpperTerm 100000000 422 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h423 : upsilonUpperTerm 100000000 423 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h424 : upsilonUpperTerm 100000000 424 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h425 : upsilonUpperTerm 100000000 425 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h426 : upsilonUpperTerm 100000000 426 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h427 : upsilonUpperTerm 100000000 427 = 137777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h428 : upsilonUpperTerm 100000000 428 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h429 : upsilonUpperTerm 100000000 429 = 280000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h430 : upsilonUpperTerm 100000000 430 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h431 : upsilonUpperTerm 100000000 431 = 100465117 := by
      rw [upsilonUpperTerm_of_factors _ _ [431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h432 : upsilonUpperTerm 100000000 432 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h433 : upsilonUpperTerm 100000000 433 = 100462963 := by
      rw [upsilonUpperTerm_of_factors _ _ [433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h434 : upsilonUpperTerm 100000000 434 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h435 : upsilonUpperTerm 100000000 435 = 321428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h436 : upsilonUpperTerm 100000000 436 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h437 : upsilonUpperTerm 100000000 437 = 121212122 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h438 : upsilonUpperTerm 100000000 438 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h439 : upsilonUpperTerm 100000000 439 = 100456622 := by
      rw [upsilonUpperTerm_of_factors _ _ [439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h440 : upsilonUpperTerm 100000000 440 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h441 : upsilonUpperTerm 100000000 441 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h442 : upsilonUpperTerm 100000000 442 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h443 : upsilonUpperTerm 100000000 443 = 100452489 := by
      rw [upsilonUpperTerm_of_factors _ _ [443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h444 : upsilonUpperTerm 100000000 444 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h445 : upsilonUpperTerm 100000000 445 = 153409091 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h446 : upsilonUpperTerm 100000000 446 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h447 : upsilonUpperTerm 100000000 447 = 202702703 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h448 : upsilonUpperTerm 100000000 448 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 416 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 416 1 = 202898551 := upsilonUpperBlock_step b0 h417
    have b2 : upsilonUpperBlock 100000000 416 2 = 202898551 := upsilonUpperBlock_step b1 h418
    have b3 : upsilonUpperBlock 100000000 416 3 = 303377020 := upsilonUpperBlock_step b2 h419
    have b4 : upsilonUpperBlock 100000000 416 4 = 303377020 := upsilonUpperBlock_step b3 h420
    have b5 : upsilonUpperBlock 100000000 416 5 = 403853211 := upsilonUpperBlock_step b4 h421
    have b6 : upsilonUpperBlock 100000000 416 6 = 403853211 := upsilonUpperBlock_step b5 h422
    have b7 : upsilonUpperBlock 100000000 416 7 = 403853211 := upsilonUpperBlock_step b6 h423
    have b8 : upsilonUpperBlock 100000000 416 8 = 403853211 := upsilonUpperBlock_step b7 h424
    have b9 : upsilonUpperBlock 100000000 416 9 = 403853211 := upsilonUpperBlock_step b8 h425
    have b10 : upsilonUpperBlock 100000000 416 10 = 403853211 := upsilonUpperBlock_step b9 h426
    have b11 : upsilonUpperBlock 100000000 416 11 = 541630989 := upsilonUpperBlock_step b10 h427
    have b12 : upsilonUpperBlock 100000000 416 12 = 541630989 := upsilonUpperBlock_step b11 h428
    have b13 : upsilonUpperBlock 100000000 416 13 = 821630990 := upsilonUpperBlock_step b12 h429
    have b14 : upsilonUpperBlock 100000000 416 14 = 821630990 := upsilonUpperBlock_step b13 h430
    have b15 : upsilonUpperBlock 100000000 416 15 = 922096107 := upsilonUpperBlock_step b14 h431
    have b16 : upsilonUpperBlock 100000000 416 16 = 922096107 := upsilonUpperBlock_step b15 h432
    have b17 : upsilonUpperBlock 100000000 416 17 = 1022559070 := upsilonUpperBlock_step b16 h433
    have b18 : upsilonUpperBlock 100000000 416 18 = 1022559070 := upsilonUpperBlock_step b17 h434
    have b19 : upsilonUpperBlock 100000000 416 19 = 1343987642 := upsilonUpperBlock_step b18 h435
    have b20 : upsilonUpperBlock 100000000 416 20 = 1343987642 := upsilonUpperBlock_step b19 h436
    have b21 : upsilonUpperBlock 100000000 416 21 = 1465199764 := upsilonUpperBlock_step b20 h437
    have b22 : upsilonUpperBlock 100000000 416 22 = 1465199764 := upsilonUpperBlock_step b21 h438
    have b23 : upsilonUpperBlock 100000000 416 23 = 1565656386 := upsilonUpperBlock_step b22 h439
    have b24 : upsilonUpperBlock 100000000 416 24 = 1565656386 := upsilonUpperBlock_step b23 h440
    have b25 : upsilonUpperBlock 100000000 416 25 = 1565656386 := upsilonUpperBlock_step b24 h441
    have b26 : upsilonUpperBlock 100000000 416 26 = 1565656386 := upsilonUpperBlock_step b25 h442
    have b27 : upsilonUpperBlock 100000000 416 27 = 1666108875 := upsilonUpperBlock_step b26 h443
    have b28 : upsilonUpperBlock 100000000 416 28 = 1666108875 := upsilonUpperBlock_step b27 h444
    have b29 : upsilonUpperBlock 100000000 416 29 = 1819517966 := upsilonUpperBlock_step b28 h445
    have b30 : upsilonUpperBlock 100000000 416 30 = 1819517966 := upsilonUpperBlock_step b29 h446
    have b31 : upsilonUpperBlock 100000000 416 31 = 2022220669 := upsilonUpperBlock_step b30 h447
    have b32 : upsilonUpperBlock 100000000 416 32 = 2022220669 := upsilonUpperBlock_step b31 h448
    exact b32
  ·
    have h449 : upsilonUpperTerm 100000000 449 = 100446429 := by
      rw [upsilonUpperTerm_of_factors _ _ [449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h450 : upsilonUpperTerm 100000000 450 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h451 : upsilonUpperTerm 100000000 451 = 126000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h452 : upsilonUpperTerm 100000000 452 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h453 : upsilonUpperTerm 100000000 453 = 202666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h454 : upsilonUpperTerm 100000000 454 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h455 : upsilonUpperTerm 100000000 455 = 233333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h456 : upsilonUpperTerm 100000000 456 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h457 : upsilonUpperTerm 100000000 457 = 100438597 := by
      rw [upsilonUpperTerm_of_factors _ _ [457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h458 : upsilonUpperTerm 100000000 458 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h459 : upsilonUpperTerm 100000000 459 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h460 : upsilonUpperTerm 100000000 460 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h461 : upsilonUpperTerm 100000000 461 = 100434783 := by
      rw [upsilonUpperTerm_of_factors _ _ [461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h462 : upsilonUpperTerm 100000000 462 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h463 : upsilonUpperTerm 100000000 463 = 100432901 := by
      rw [upsilonUpperTerm_of_factors _ _ [463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h464 : upsilonUpperTerm 100000000 464 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 448 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 448 1 = 100446429 := upsilonUpperBlock_step b0 h449
    have b2 : upsilonUpperBlock 100000000 448 2 = 100446429 := upsilonUpperBlock_step b1 h450
    have b3 : upsilonUpperBlock 100000000 448 3 = 226446430 := upsilonUpperBlock_step b2 h451
    have b4 : upsilonUpperBlock 100000000 448 4 = 226446430 := upsilonUpperBlock_step b3 h452
    have b5 : upsilonUpperBlock 100000000 448 5 = 429113097 := upsilonUpperBlock_step b4 h453
    have b6 : upsilonUpperBlock 100000000 448 6 = 429113097 := upsilonUpperBlock_step b5 h454
    have b7 : upsilonUpperBlock 100000000 448 7 = 662446431 := upsilonUpperBlock_step b6 h455
    have b8 : upsilonUpperBlock 100000000 448 8 = 662446431 := upsilonUpperBlock_step b7 h456
    have b9 : upsilonUpperBlock 100000000 448 9 = 762885028 := upsilonUpperBlock_step b8 h457
    have b10 : upsilonUpperBlock 100000000 448 10 = 762885028 := upsilonUpperBlock_step b9 h458
    have b11 : upsilonUpperBlock 100000000 448 11 = 762885028 := upsilonUpperBlock_step b10 h459
    have b12 : upsilonUpperBlock 100000000 448 12 = 762885028 := upsilonUpperBlock_step b11 h460
    have b13 : upsilonUpperBlock 100000000 448 13 = 863319811 := upsilonUpperBlock_step b12 h461
    have b14 : upsilonUpperBlock 100000000 448 14 = 863319811 := upsilonUpperBlock_step b13 h462
    have b15 : upsilonUpperBlock 100000000 448 15 = 963752712 := upsilonUpperBlock_step b14 h463
    have b16 : upsilonUpperBlock 100000000 448 16 = 963752712 := upsilonUpperBlock_step b15 h464
    exact b16

end Subcubic.UpsilonFinite
