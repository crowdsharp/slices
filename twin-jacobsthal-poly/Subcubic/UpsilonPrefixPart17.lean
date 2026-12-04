import Subcubic.UpsilonPrefixPart15

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_17 :
    upsilonUpperBlock 100000000 3296 32 = 2091674917 ∧
    upsilonUpperBlock 100000000 3328 32 = 2081931633 ∧
    upsilonUpperBlock 100000000 3360 32 = 1939042790 ∧
    upsilonUpperBlock 100000000 3392 32 = 2303443780 ∧
    upsilonUpperBlock 100000000 3424 32 = 2005964663 ∧
    upsilonUpperBlock 100000000 3456 32 = 1577394488 ∧
    upsilonUpperBlock 100000000 3488 32 = 2059712239 ∧
    upsilonUpperBlock 100000000 3520 32 = 1758018898 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h3297 : upsilonUpperTerm 100000000 3297 = 270085471 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3298 : upsilonUpperTerm 100000000 3298 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3299 : upsilonUpperTerm 100000000 3299 = 100060643 := by
      rw [upsilonUpperTerm_of_factors _ _ [3299] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3300 : upsilonUpperTerm 100000000 3300 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3301 : upsilonUpperTerm 100000000 3301 = 100060607 := by
      rw [upsilonUpperTerm_of_factors _ _ [3301] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3302 : upsilonUpperTerm 100000000 3302 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3303 : upsilonUpperTerm 100000000 3303 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3304 : upsilonUpperTerm 100000000 3304 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3305 : upsilonUpperTerm 100000000 3305 = 150454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,661] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3306 : upsilonUpperTerm 100000000 3306 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3307 : upsilonUpperTerm 100000000 3307 = 100060497 := by
      rw [upsilonUpperTerm_of_factors _ _ [3307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3308 : upsilonUpperTerm 100000000 3308 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3309 : upsilonUpperTerm 100000000 3309 = 200362977 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3310 : upsilonUpperTerm 100000000 3310 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3311 : upsilonUpperTerm 100000000 3311 = 167619048 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3312 : upsilonUpperTerm 100000000 3312 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3313 : upsilonUpperTerm 100000000 3313 = 100060387 := by
      rw [upsilonUpperTerm_of_factors _ _ [3313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3314 : upsilonUpperTerm 100000000 3314 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3315 : upsilonUpperTerm 100000000 3315 = 393750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3316 : upsilonUpperTerm 100000000 3316 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3317 : upsilonUpperTerm 100000000 3317 = 108679246 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3318 : upsilonUpperTerm 100000000 3318 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3319 : upsilonUpperTerm 100000000 3319 = 100060278 := by
      rw [upsilonUpperTerm_of_factors _ _ [3319] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3320 : upsilonUpperTerm 100000000 3320 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3321 : upsilonUpperTerm 100000000 3321 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3322 : upsilonUpperTerm 100000000 3322 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3323 : upsilonUpperTerm 100000000 3323 = 100060205 := by
      rw [upsilonUpperTerm_of_factors _ _ [3323] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3324 : upsilonUpperTerm 100000000 3324 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3325 : upsilonUpperTerm 100000000 3325 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3326 : upsilonUpperTerm 100000000 3326 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3327 : upsilonUpperTerm 100000000 3327 = 200361011 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3328 : upsilonUpperTerm 100000000 3328 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3296 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3296 1 = 270085471 := upsilonUpperBlock_step b0 h3297
    have b2 : upsilonUpperBlock 100000000 3296 2 = 270085471 := upsilonUpperBlock_step b1 h3298
    have b3 : upsilonUpperBlock 100000000 3296 3 = 370146114 := upsilonUpperBlock_step b2 h3299
    have b4 : upsilonUpperBlock 100000000 3296 4 = 370146114 := upsilonUpperBlock_step b3 h3300
    have b5 : upsilonUpperBlock 100000000 3296 5 = 470206721 := upsilonUpperBlock_step b4 h3301
    have b6 : upsilonUpperBlock 100000000 3296 6 = 470206721 := upsilonUpperBlock_step b5 h3302
    have b7 : upsilonUpperBlock 100000000 3296 7 = 470206721 := upsilonUpperBlock_step b6 h3303
    have b8 : upsilonUpperBlock 100000000 3296 8 = 470206721 := upsilonUpperBlock_step b7 h3304
    have b9 : upsilonUpperBlock 100000000 3296 9 = 620661267 := upsilonUpperBlock_step b8 h3305
    have b10 : upsilonUpperBlock 100000000 3296 10 = 620661267 := upsilonUpperBlock_step b9 h3306
    have b11 : upsilonUpperBlock 100000000 3296 11 = 720721764 := upsilonUpperBlock_step b10 h3307
    have b12 : upsilonUpperBlock 100000000 3296 12 = 720721764 := upsilonUpperBlock_step b11 h3308
    have b13 : upsilonUpperBlock 100000000 3296 13 = 921084741 := upsilonUpperBlock_step b12 h3309
    have b14 : upsilonUpperBlock 100000000 3296 14 = 921084741 := upsilonUpperBlock_step b13 h3310
    have b15 : upsilonUpperBlock 100000000 3296 15 = 1088703789 := upsilonUpperBlock_step b14 h3311
    have b16 : upsilonUpperBlock 100000000 3296 16 = 1088703789 := upsilonUpperBlock_step b15 h3312
    have b17 : upsilonUpperBlock 100000000 3296 17 = 1188764176 := upsilonUpperBlock_step b16 h3313
    have b18 : upsilonUpperBlock 100000000 3296 18 = 1188764176 := upsilonUpperBlock_step b17 h3314
    have b19 : upsilonUpperBlock 100000000 3296 19 = 1582514177 := upsilonUpperBlock_step b18 h3315
    have b20 : upsilonUpperBlock 100000000 3296 20 = 1582514177 := upsilonUpperBlock_step b19 h3316
    have b21 : upsilonUpperBlock 100000000 3296 21 = 1691193423 := upsilonUpperBlock_step b20 h3317
    have b22 : upsilonUpperBlock 100000000 3296 22 = 1691193423 := upsilonUpperBlock_step b21 h3318
    have b23 : upsilonUpperBlock 100000000 3296 23 = 1791253701 := upsilonUpperBlock_step b22 h3319
    have b24 : upsilonUpperBlock 100000000 3296 24 = 1791253701 := upsilonUpperBlock_step b23 h3320
    have b25 : upsilonUpperBlock 100000000 3296 25 = 1791253701 := upsilonUpperBlock_step b24 h3321
    have b26 : upsilonUpperBlock 100000000 3296 26 = 1791253701 := upsilonUpperBlock_step b25 h3322
    have b27 : upsilonUpperBlock 100000000 3296 27 = 1891313906 := upsilonUpperBlock_step b26 h3323
    have b28 : upsilonUpperBlock 100000000 3296 28 = 1891313906 := upsilonUpperBlock_step b27 h3324
    have b29 : upsilonUpperBlock 100000000 3296 29 = 1891313906 := upsilonUpperBlock_step b28 h3325
    have b30 : upsilonUpperBlock 100000000 3296 30 = 1891313906 := upsilonUpperBlock_step b29 h3326
    have b31 : upsilonUpperBlock 100000000 3296 31 = 2091674917 := upsilonUpperBlock_step b30 h3327
    have b32 : upsilonUpperBlock 100000000 3296 32 = 2091674917 := upsilonUpperBlock_step b31 h3328
    exact b32
  ·
    have h3329 : upsilonUpperTerm 100000000 3329 = 100060097 := by
      rw [upsilonUpperTerm_of_factors _ _ [3329] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3330 : upsilonUpperTerm 100000000 3330 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3331 : upsilonUpperTerm 100000000 3331 = 100060061 := by
      rw [upsilonUpperTerm_of_factors _ _ [3331] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3332 : upsilonUpperTerm 100000000 3332 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3333 : upsilonUpperTerm 100000000 3333 = 244800001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3334 : upsilonUpperTerm 100000000 3334 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3335 : upsilonUpperTerm 100000000 3335 = 175324676 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,23,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3336 : upsilonUpperTerm 100000000 3336 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3337 : upsilonUpperTerm 100000000 3337 = 107329193 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3338 : upsilonUpperTerm 100000000 3338 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3339 : upsilonUpperTerm 100000000 3339 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3340 : upsilonUpperTerm 100000000 3340 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3341 : upsilonUpperTerm 100000000 3341 = 117578126 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3342 : upsilonUpperTerm 100000000 3342 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3343 : upsilonUpperTerm 100000000 3343 = 100059845 := by
      rw [upsilonUpperTerm_of_factors _ _ [3343] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3344 : upsilonUpperTerm 100000000 3344 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3345 : upsilonUpperTerm 100000000 3345 = 302702703 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3346 : upsilonUpperTerm 100000000 3346 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3347 : upsilonUpperTerm 100000000 3347 = 100059773 := by
      rw [upsilonUpperTerm_of_factors _ _ [3347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3348 : upsilonUpperTerm 100000000 3348 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3349 : upsilonUpperTerm 100000000 3349 = 113647960 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3350 : upsilonUpperTerm 100000000 3350 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3351 : upsilonUpperTerm 100000000 3351 = 200358423 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1117] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3352 : upsilonUpperTerm 100000000 3352 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3353 : upsilonUpperTerm 100000000 3353 = 133891214 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3354 : upsilonUpperTerm 100000000 3354 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3355 : upsilonUpperTerm 100000000 3355 = 186000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3356 : upsilonUpperTerm 100000000 3356 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3357 : upsilonUpperTerm 100000000 3357 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3358 : upsilonUpperTerm 100000000 3358 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3359 : upsilonUpperTerm 100000000 3359 = 100059560 := by
      rw [upsilonUpperTerm_of_factors _ _ [3359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3360 : upsilonUpperTerm 100000000 3360 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3328 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3328 1 = 100060097 := upsilonUpperBlock_step b0 h3329
    have b2 : upsilonUpperBlock 100000000 3328 2 = 100060097 := upsilonUpperBlock_step b1 h3330
    have b3 : upsilonUpperBlock 100000000 3328 3 = 200120158 := upsilonUpperBlock_step b2 h3331
    have b4 : upsilonUpperBlock 100000000 3328 4 = 200120158 := upsilonUpperBlock_step b3 h3332
    have b5 : upsilonUpperBlock 100000000 3328 5 = 444920159 := upsilonUpperBlock_step b4 h3333
    have b6 : upsilonUpperBlock 100000000 3328 6 = 444920159 := upsilonUpperBlock_step b5 h3334
    have b7 : upsilonUpperBlock 100000000 3328 7 = 620244835 := upsilonUpperBlock_step b6 h3335
    have b8 : upsilonUpperBlock 100000000 3328 8 = 620244835 := upsilonUpperBlock_step b7 h3336
    have b9 : upsilonUpperBlock 100000000 3328 9 = 727574028 := upsilonUpperBlock_step b8 h3337
    have b10 : upsilonUpperBlock 100000000 3328 10 = 727574028 := upsilonUpperBlock_step b9 h3338
    have b11 : upsilonUpperBlock 100000000 3328 11 = 727574028 := upsilonUpperBlock_step b10 h3339
    have b12 : upsilonUpperBlock 100000000 3328 12 = 727574028 := upsilonUpperBlock_step b11 h3340
    have b13 : upsilonUpperBlock 100000000 3328 13 = 845152154 := upsilonUpperBlock_step b12 h3341
    have b14 : upsilonUpperBlock 100000000 3328 14 = 845152154 := upsilonUpperBlock_step b13 h3342
    have b15 : upsilonUpperBlock 100000000 3328 15 = 945211999 := upsilonUpperBlock_step b14 h3343
    have b16 : upsilonUpperBlock 100000000 3328 16 = 945211999 := upsilonUpperBlock_step b15 h3344
    have b17 : upsilonUpperBlock 100000000 3328 17 = 1247914702 := upsilonUpperBlock_step b16 h3345
    have b18 : upsilonUpperBlock 100000000 3328 18 = 1247914702 := upsilonUpperBlock_step b17 h3346
    have b19 : upsilonUpperBlock 100000000 3328 19 = 1347974475 := upsilonUpperBlock_step b18 h3347
    have b20 : upsilonUpperBlock 100000000 3328 20 = 1347974475 := upsilonUpperBlock_step b19 h3348
    have b21 : upsilonUpperBlock 100000000 3328 21 = 1461622435 := upsilonUpperBlock_step b20 h3349
    have b22 : upsilonUpperBlock 100000000 3328 22 = 1461622435 := upsilonUpperBlock_step b21 h3350
    have b23 : upsilonUpperBlock 100000000 3328 23 = 1661980858 := upsilonUpperBlock_step b22 h3351
    have b24 : upsilonUpperBlock 100000000 3328 24 = 1661980858 := upsilonUpperBlock_step b23 h3352
    have b25 : upsilonUpperBlock 100000000 3328 25 = 1795872072 := upsilonUpperBlock_step b24 h3353
    have b26 : upsilonUpperBlock 100000000 3328 26 = 1795872072 := upsilonUpperBlock_step b25 h3354
    have b27 : upsilonUpperBlock 100000000 3328 27 = 1981872073 := upsilonUpperBlock_step b26 h3355
    have b28 : upsilonUpperBlock 100000000 3328 28 = 1981872073 := upsilonUpperBlock_step b27 h3356
    have b29 : upsilonUpperBlock 100000000 3328 29 = 1981872073 := upsilonUpperBlock_step b28 h3357
    have b30 : upsilonUpperBlock 100000000 3328 30 = 1981872073 := upsilonUpperBlock_step b29 h3358
    have b31 : upsilonUpperBlock 100000000 3328 31 = 2081931633 := upsilonUpperBlock_step b30 h3359
    have b32 : upsilonUpperBlock 100000000 3328 32 = 2081931633 := upsilonUpperBlock_step b31 h3360
    exact b32
  ·
    have h3361 : upsilonUpperTerm 100000000 3361 = 100059524 := by
      rw [upsilonUpperTerm_of_factors _ _ [3361] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3362 : upsilonUpperTerm 100000000 3362 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3363 : upsilonUpperTerm 100000000 3363 = 229885058 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3364 : upsilonUpperTerm 100000000 3364 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3365 : upsilonUpperTerm 100000000 3365 = 150446429 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,673] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3366 : upsilonUpperTerm 100000000 3366 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3367 : upsilonUpperTerm 100000000 3367 = 164197531 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3368 : upsilonUpperTerm 100000000 3368 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3369 : upsilonUpperTerm 100000000 3369 = 200356507 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1123] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3370 : upsilonUpperTerm 100000000 3370 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3371 : upsilonUpperTerm 100000000 3371 = 100059348 := by
      rw [upsilonUpperTerm_of_factors _ _ [3371] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3372 : upsilonUpperTerm 100000000 3372 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3373 : upsilonUpperTerm 100000000 3373 = 100059312 := by
      rw [upsilonUpperTerm_of_factors _ _ [3373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3374 : upsilonUpperTerm 100000000 3374 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3375 : upsilonUpperTerm 100000000 3375 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3376 : upsilonUpperTerm 100000000 3376 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3377 : upsilonUpperTerm 100000000 3377 = 120784314 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3378 : upsilonUpperTerm 100000000 3378 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3379 : upsilonUpperTerm 100000000 3379 = 108641976 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3380 : upsilonUpperTerm 100000000 3380 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3381 : upsilonUpperTerm 100000000 3381 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3382 : upsilonUpperTerm 100000000 3382 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3383 : upsilonUpperTerm 100000000 3383 = 113636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3384 : upsilonUpperTerm 100000000 3384 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3385 : upsilonUpperTerm 100000000 3385 = 150443787 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3386 : upsilonUpperTerm 100000000 3386 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3387 : upsilonUpperTerm 100000000 3387 = 200354610 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3388 : upsilonUpperTerm 100000000 3388 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3389 : upsilonUpperTerm 100000000 3389 = 100059032 := by
      rw [upsilonUpperTerm_of_factors _ _ [3389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3390 : upsilonUpperTerm 100000000 3390 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3391 : upsilonUpperTerm 100000000 3391 = 100058998 := by
      rw [upsilonUpperTerm_of_factors _ _ [3391] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3392 : upsilonUpperTerm 100000000 3392 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3360 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3360 1 = 100059524 := upsilonUpperBlock_step b0 h3361
    have b2 : upsilonUpperBlock 100000000 3360 2 = 100059524 := upsilonUpperBlock_step b1 h3362
    have b3 : upsilonUpperBlock 100000000 3360 3 = 329944582 := upsilonUpperBlock_step b2 h3363
    have b4 : upsilonUpperBlock 100000000 3360 4 = 329944582 := upsilonUpperBlock_step b3 h3364
    have b5 : upsilonUpperBlock 100000000 3360 5 = 480391011 := upsilonUpperBlock_step b4 h3365
    have b6 : upsilonUpperBlock 100000000 3360 6 = 480391011 := upsilonUpperBlock_step b5 h3366
    have b7 : upsilonUpperBlock 100000000 3360 7 = 644588542 := upsilonUpperBlock_step b6 h3367
    have b8 : upsilonUpperBlock 100000000 3360 8 = 644588542 := upsilonUpperBlock_step b7 h3368
    have b9 : upsilonUpperBlock 100000000 3360 9 = 844945049 := upsilonUpperBlock_step b8 h3369
    have b10 : upsilonUpperBlock 100000000 3360 10 = 844945049 := upsilonUpperBlock_step b9 h3370
    have b11 : upsilonUpperBlock 100000000 3360 11 = 945004397 := upsilonUpperBlock_step b10 h3371
    have b12 : upsilonUpperBlock 100000000 3360 12 = 945004397 := upsilonUpperBlock_step b11 h3372
    have b13 : upsilonUpperBlock 100000000 3360 13 = 1045063709 := upsilonUpperBlock_step b12 h3373
    have b14 : upsilonUpperBlock 100000000 3360 14 = 1045063709 := upsilonUpperBlock_step b13 h3374
    have b15 : upsilonUpperBlock 100000000 3360 15 = 1045063709 := upsilonUpperBlock_step b14 h3375
    have b16 : upsilonUpperBlock 100000000 3360 16 = 1045063709 := upsilonUpperBlock_step b15 h3376
    have b17 : upsilonUpperBlock 100000000 3360 17 = 1165848023 := upsilonUpperBlock_step b16 h3377
    have b18 : upsilonUpperBlock 100000000 3360 18 = 1165848023 := upsilonUpperBlock_step b17 h3378
    have b19 : upsilonUpperBlock 100000000 3360 19 = 1274489999 := upsilonUpperBlock_step b18 h3379
    have b20 : upsilonUpperBlock 100000000 3360 20 = 1274489999 := upsilonUpperBlock_step b19 h3380
    have b21 : upsilonUpperBlock 100000000 3360 21 = 1274489999 := upsilonUpperBlock_step b20 h3381
    have b22 : upsilonUpperBlock 100000000 3360 22 = 1274489999 := upsilonUpperBlock_step b21 h3382
    have b23 : upsilonUpperBlock 100000000 3360 23 = 1388126363 := upsilonUpperBlock_step b22 h3383
    have b24 : upsilonUpperBlock 100000000 3360 24 = 1388126363 := upsilonUpperBlock_step b23 h3384
    have b25 : upsilonUpperBlock 100000000 3360 25 = 1538570150 := upsilonUpperBlock_step b24 h3385
    have b26 : upsilonUpperBlock 100000000 3360 26 = 1538570150 := upsilonUpperBlock_step b25 h3386
    have b27 : upsilonUpperBlock 100000000 3360 27 = 1738924760 := upsilonUpperBlock_step b26 h3387
    have b28 : upsilonUpperBlock 100000000 3360 28 = 1738924760 := upsilonUpperBlock_step b27 h3388
    have b29 : upsilonUpperBlock 100000000 3360 29 = 1838983792 := upsilonUpperBlock_step b28 h3389
    have b30 : upsilonUpperBlock 100000000 3360 30 = 1838983792 := upsilonUpperBlock_step b29 h3390
    have b31 : upsilonUpperBlock 100000000 3360 31 = 1939042790 := upsilonUpperBlock_step b30 h3391
    have b32 : upsilonUpperBlock 100000000 3360 32 = 1939042790 := upsilonUpperBlock_step b31 h3392
    exact b32
  ·
    have h3393 : upsilonUpperTerm 100000000 3393 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3394 : upsilonUpperTerm 100000000 3394 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3395 : upsilonUpperTerm 100000000 3395 = 204166667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3396 : upsilonUpperTerm 100000000 3396 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3397 : upsilonUpperTerm 100000000 3397 = 107448108 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3398 : upsilonUpperTerm 100000000 3398 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3399 : upsilonUpperTerm 100000000 3399 = 244705883 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3400 : upsilonUpperTerm 100000000 3400 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3401 : upsilonUpperTerm 100000000 3401 = 112359551 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3402 : upsilonUpperTerm 100000000 3402 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3403 : upsilonUpperTerm 100000000 3403 = 107560976 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3404 : upsilonUpperTerm 100000000 3404 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3405 : upsilonUpperTerm 100000000 3405 = 302654868 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3406 : upsilonUpperTerm 100000000 3406 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3407 : upsilonUpperTerm 100000000 3407 = 100058720 := by
      rw [upsilonUpperTerm_of_factors _ _ [3407] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3408 : upsilonUpperTerm 100000000 3408 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3409 : upsilonUpperTerm 100000000 3409 = 133882031 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3410 : upsilonUpperTerm 100000000 3410 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3411 : upsilonUpperTerm 100000000 3411 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3412 : upsilonUpperTerm 100000000 3412 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3413 : upsilonUpperTerm 100000000 3413 = 100058617 := by
      rw [upsilonUpperTerm_of_factors _ _ [3413] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3414 : upsilonUpperTerm 100000000 3414 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3415 : upsilonUpperTerm 100000000 3415 = 150439883 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3416 : upsilonUpperTerm 100000000 3416 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3417 : upsilonUpperTerm 100000000 3417 = 231818182 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3418 : upsilonUpperTerm 100000000 3418 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3419 : upsilonUpperTerm 100000000 3419 = 117557252 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3420 : upsilonUpperTerm 100000000 3420 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3421 : upsilonUpperTerm 100000000 3421 = 120774194 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3422 : upsilonUpperTerm 100000000 3422 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3423 : upsilonUpperTerm 100000000 3423 = 269958848 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3424 : upsilonUpperTerm 100000000 3424 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3392 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3392 1 = 0 := upsilonUpperBlock_step b0 h3393
    have b2 : upsilonUpperBlock 100000000 3392 2 = 0 := upsilonUpperBlock_step b1 h3394
    have b3 : upsilonUpperBlock 100000000 3392 3 = 204166667 := upsilonUpperBlock_step b2 h3395
    have b4 : upsilonUpperBlock 100000000 3392 4 = 204166667 := upsilonUpperBlock_step b3 h3396
    have b5 : upsilonUpperBlock 100000000 3392 5 = 311614775 := upsilonUpperBlock_step b4 h3397
    have b6 : upsilonUpperBlock 100000000 3392 6 = 311614775 := upsilonUpperBlock_step b5 h3398
    have b7 : upsilonUpperBlock 100000000 3392 7 = 556320658 := upsilonUpperBlock_step b6 h3399
    have b8 : upsilonUpperBlock 100000000 3392 8 = 556320658 := upsilonUpperBlock_step b7 h3400
    have b9 : upsilonUpperBlock 100000000 3392 9 = 668680209 := upsilonUpperBlock_step b8 h3401
    have b10 : upsilonUpperBlock 100000000 3392 10 = 668680209 := upsilonUpperBlock_step b9 h3402
    have b11 : upsilonUpperBlock 100000000 3392 11 = 776241185 := upsilonUpperBlock_step b10 h3403
    have b12 : upsilonUpperBlock 100000000 3392 12 = 776241185 := upsilonUpperBlock_step b11 h3404
    have b13 : upsilonUpperBlock 100000000 3392 13 = 1078896053 := upsilonUpperBlock_step b12 h3405
    have b14 : upsilonUpperBlock 100000000 3392 14 = 1078896053 := upsilonUpperBlock_step b13 h3406
    have b15 : upsilonUpperBlock 100000000 3392 15 = 1178954773 := upsilonUpperBlock_step b14 h3407
    have b16 : upsilonUpperBlock 100000000 3392 16 = 1178954773 := upsilonUpperBlock_step b15 h3408
    have b17 : upsilonUpperBlock 100000000 3392 17 = 1312836804 := upsilonUpperBlock_step b16 h3409
    have b18 : upsilonUpperBlock 100000000 3392 18 = 1312836804 := upsilonUpperBlock_step b17 h3410
    have b19 : upsilonUpperBlock 100000000 3392 19 = 1312836804 := upsilonUpperBlock_step b18 h3411
    have b20 : upsilonUpperBlock 100000000 3392 20 = 1312836804 := upsilonUpperBlock_step b19 h3412
    have b21 : upsilonUpperBlock 100000000 3392 21 = 1412895421 := upsilonUpperBlock_step b20 h3413
    have b22 : upsilonUpperBlock 100000000 3392 22 = 1412895421 := upsilonUpperBlock_step b21 h3414
    have b23 : upsilonUpperBlock 100000000 3392 23 = 1563335304 := upsilonUpperBlock_step b22 h3415
    have b24 : upsilonUpperBlock 100000000 3392 24 = 1563335304 := upsilonUpperBlock_step b23 h3416
    have b25 : upsilonUpperBlock 100000000 3392 25 = 1795153486 := upsilonUpperBlock_step b24 h3417
    have b26 : upsilonUpperBlock 100000000 3392 26 = 1795153486 := upsilonUpperBlock_step b25 h3418
    have b27 : upsilonUpperBlock 100000000 3392 27 = 1912710738 := upsilonUpperBlock_step b26 h3419
    have b28 : upsilonUpperBlock 100000000 3392 28 = 1912710738 := upsilonUpperBlock_step b27 h3420
    have b29 : upsilonUpperBlock 100000000 3392 29 = 2033484932 := upsilonUpperBlock_step b28 h3421
    have b30 : upsilonUpperBlock 100000000 3392 30 = 2033484932 := upsilonUpperBlock_step b29 h3422
    have b31 : upsilonUpperBlock 100000000 3392 31 = 2303443780 := upsilonUpperBlock_step b30 h3423
    have b32 : upsilonUpperBlock 100000000 3392 32 = 2303443780 := upsilonUpperBlock_step b31 h3424
    exact b32
  ·
    have h3425 : upsilonUpperTerm 100000000 3425 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3426 : upsilonUpperTerm 100000000 3426 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3427 : upsilonUpperTerm 100000000 3427 = 110565111 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3428 : upsilonUpperTerm 100000000 3428 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3429 : upsilonUpperTerm 100000000 3429 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3430 : upsilonUpperTerm 100000000 3430 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3431 : upsilonUpperTerm 100000000 3431 = 107246377 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3432 : upsilonUpperTerm 100000000 3432 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3433 : upsilonUpperTerm 100000000 3433 = 100058276 := by
      rw [upsilonUpperTerm_of_factors _ _ [3433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3434 : upsilonUpperTerm 100000000 3434 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3435 : upsilonUpperTerm 100000000 3435 = 302631579 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3436 : upsilonUpperTerm 100000000 3436 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3437 : upsilonUpperTerm 100000000 3437 = 133877552 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3438 : upsilonUpperTerm 100000000 3438 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3439 : upsilonUpperTerm 100000000 3439 = 112345680 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3440 : upsilonUpperTerm 100000000 3440 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3441 : upsilonUpperTerm 100000000 3441 = 225185186 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,31,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3442 : upsilonUpperTerm 100000000 3442 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3443 : upsilonUpperTerm 100000000 3443 = 120769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3444 : upsilonUpperTerm 100000000 3444 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3445 : upsilonUpperTerm 100000000 3445 = 181730770 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3446 : upsilonUpperTerm 100000000 3446 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3447 : upsilonUpperTerm 100000000 3447 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3448 : upsilonUpperTerm 100000000 3448 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3449 : upsilonUpperTerm 100000000 3449 = 100058005 := by
      rw [upsilonUpperTerm_of_factors _ _ [3449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3450 : upsilonUpperTerm 100000000 3450 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3451 : upsilonUpperTerm 100000000 3451 = 160714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3452 : upsilonUpperTerm 100000000 3452 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3453 : upsilonUpperTerm 100000000 3453 = 200347827 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3454 : upsilonUpperTerm 100000000 3454 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3455 : upsilonUpperTerm 100000000 3455 = 150434783 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3456 : upsilonUpperTerm 100000000 3456 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3424 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3424 1 = 0 := upsilonUpperBlock_step b0 h3425
    have b2 : upsilonUpperBlock 100000000 3424 2 = 0 := upsilonUpperBlock_step b1 h3426
    have b3 : upsilonUpperBlock 100000000 3424 3 = 110565111 := upsilonUpperBlock_step b2 h3427
    have b4 : upsilonUpperBlock 100000000 3424 4 = 110565111 := upsilonUpperBlock_step b3 h3428
    have b5 : upsilonUpperBlock 100000000 3424 5 = 110565111 := upsilonUpperBlock_step b4 h3429
    have b6 : upsilonUpperBlock 100000000 3424 6 = 110565111 := upsilonUpperBlock_step b5 h3430
    have b7 : upsilonUpperBlock 100000000 3424 7 = 217811488 := upsilonUpperBlock_step b6 h3431
    have b8 : upsilonUpperBlock 100000000 3424 8 = 217811488 := upsilonUpperBlock_step b7 h3432
    have b9 : upsilonUpperBlock 100000000 3424 9 = 317869764 := upsilonUpperBlock_step b8 h3433
    have b10 : upsilonUpperBlock 100000000 3424 10 = 317869764 := upsilonUpperBlock_step b9 h3434
    have b11 : upsilonUpperBlock 100000000 3424 11 = 620501343 := upsilonUpperBlock_step b10 h3435
    have b12 : upsilonUpperBlock 100000000 3424 12 = 620501343 := upsilonUpperBlock_step b11 h3436
    have b13 : upsilonUpperBlock 100000000 3424 13 = 754378895 := upsilonUpperBlock_step b12 h3437
    have b14 : upsilonUpperBlock 100000000 3424 14 = 754378895 := upsilonUpperBlock_step b13 h3438
    have b15 : upsilonUpperBlock 100000000 3424 15 = 866724575 := upsilonUpperBlock_step b14 h3439
    have b16 : upsilonUpperBlock 100000000 3424 16 = 866724575 := upsilonUpperBlock_step b15 h3440
    have b17 : upsilonUpperBlock 100000000 3424 17 = 1091909761 := upsilonUpperBlock_step b16 h3441
    have b18 : upsilonUpperBlock 100000000 3424 18 = 1091909761 := upsilonUpperBlock_step b17 h3442
    have b19 : upsilonUpperBlock 100000000 3424 19 = 1212678992 := upsilonUpperBlock_step b18 h3443
    have b20 : upsilonUpperBlock 100000000 3424 20 = 1212678992 := upsilonUpperBlock_step b19 h3444
    have b21 : upsilonUpperBlock 100000000 3424 21 = 1394409762 := upsilonUpperBlock_step b20 h3445
    have b22 : upsilonUpperBlock 100000000 3424 22 = 1394409762 := upsilonUpperBlock_step b21 h3446
    have b23 : upsilonUpperBlock 100000000 3424 23 = 1394409762 := upsilonUpperBlock_step b22 h3447
    have b24 : upsilonUpperBlock 100000000 3424 24 = 1394409762 := upsilonUpperBlock_step b23 h3448
    have b25 : upsilonUpperBlock 100000000 3424 25 = 1494467767 := upsilonUpperBlock_step b24 h3449
    have b26 : upsilonUpperBlock 100000000 3424 26 = 1494467767 := upsilonUpperBlock_step b25 h3450
    have b27 : upsilonUpperBlock 100000000 3424 27 = 1655182053 := upsilonUpperBlock_step b26 h3451
    have b28 : upsilonUpperBlock 100000000 3424 28 = 1655182053 := upsilonUpperBlock_step b27 h3452
    have b29 : upsilonUpperBlock 100000000 3424 29 = 1855529880 := upsilonUpperBlock_step b28 h3453
    have b30 : upsilonUpperBlock 100000000 3424 30 = 1855529880 := upsilonUpperBlock_step b29 h3454
    have b31 : upsilonUpperBlock 100000000 3424 31 = 2005964663 := upsilonUpperBlock_step b30 h3455
    have b32 : upsilonUpperBlock 100000000 3424 32 = 2005964663 := upsilonUpperBlock_step b31 h3456
    exact b32
  ·
    have h3457 : upsilonUpperTerm 100000000 3457 = 100057871 := by
      rw [upsilonUpperTerm_of_factors _ _ [3457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3458 : upsilonUpperTerm 100000000 3458 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3459 : upsilonUpperTerm 100000000 3459 = 200347223 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3460 : upsilonUpperTerm 100000000 3460 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3461 : upsilonUpperTerm 100000000 3461 = 100057804 := by
      rw [upsilonUpperTerm_of_factors _ _ [3461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3462 : upsilonUpperTerm 100000000 3462 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3463 : upsilonUpperTerm 100000000 3463 = 100057771 := by
      rw [upsilonUpperTerm_of_factors _ _ [3463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3464 : upsilonUpperTerm 100000000 3464 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3465 : upsilonUpperTerm 100000000 3465 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3466 : upsilonUpperTerm 100000000 3466 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3467 : upsilonUpperTerm 100000000 3467 = 100057704 := by
      rw [upsilonUpperTerm_of_factors _ _ [3467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3468 : upsilonUpperTerm 100000000 3468 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3469 : upsilonUpperTerm 100000000 3469 = 100057671 := by
      rw [upsilonUpperTerm_of_factors _ _ [3469] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3470 : upsilonUpperTerm 100000000 3470 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3471 : upsilonUpperTerm 100000000 3471 = 238636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3472 : upsilonUpperTerm 100000000 3472 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3473 : upsilonUpperTerm 100000000 3473 = 110545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3474 : upsilonUpperTerm 100000000 3474 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3475 : upsilonUpperTerm 100000000 3475 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3476 : upsilonUpperTerm 100000000 3476 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3477 : upsilonUpperTerm 100000000 3477 = 229629630 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3478 : upsilonUpperTerm 100000000 3478 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3479 : upsilonUpperTerm 100000000 3479 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3480 : upsilonUpperTerm 100000000 3480 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3481 : upsilonUpperTerm 100000000 3481 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [59,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3482 : upsilonUpperTerm 100000000 3482 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3483 : upsilonUpperTerm 100000000 3483 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3484 : upsilonUpperTerm 100000000 3484 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3485 : upsilonUpperTerm 100000000 3485 = 177187501 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3486 : upsilonUpperTerm 100000000 3486 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3487 : upsilonUpperTerm 100000000 3487 = 120759494 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3488 : upsilonUpperTerm 100000000 3488 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3456 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3456 1 = 100057871 := upsilonUpperBlock_step b0 h3457
    have b2 : upsilonUpperBlock 100000000 3456 2 = 100057871 := upsilonUpperBlock_step b1 h3458
    have b3 : upsilonUpperBlock 100000000 3456 3 = 300405094 := upsilonUpperBlock_step b2 h3459
    have b4 : upsilonUpperBlock 100000000 3456 4 = 300405094 := upsilonUpperBlock_step b3 h3460
    have b5 : upsilonUpperBlock 100000000 3456 5 = 400462898 := upsilonUpperBlock_step b4 h3461
    have b6 : upsilonUpperBlock 100000000 3456 6 = 400462898 := upsilonUpperBlock_step b5 h3462
    have b7 : upsilonUpperBlock 100000000 3456 7 = 500520669 := upsilonUpperBlock_step b6 h3463
    have b8 : upsilonUpperBlock 100000000 3456 8 = 500520669 := upsilonUpperBlock_step b7 h3464
    have b9 : upsilonUpperBlock 100000000 3456 9 = 500520669 := upsilonUpperBlock_step b8 h3465
    have b10 : upsilonUpperBlock 100000000 3456 10 = 500520669 := upsilonUpperBlock_step b9 h3466
    have b11 : upsilonUpperBlock 100000000 3456 11 = 600578373 := upsilonUpperBlock_step b10 h3467
    have b12 : upsilonUpperBlock 100000000 3456 12 = 600578373 := upsilonUpperBlock_step b11 h3468
    have b13 : upsilonUpperBlock 100000000 3456 13 = 700636044 := upsilonUpperBlock_step b12 h3469
    have b14 : upsilonUpperBlock 100000000 3456 14 = 700636044 := upsilonUpperBlock_step b13 h3470
    have b15 : upsilonUpperBlock 100000000 3456 15 = 939272408 := upsilonUpperBlock_step b14 h3471
    have b16 : upsilonUpperBlock 100000000 3456 16 = 939272408 := upsilonUpperBlock_step b15 h3472
    have b17 : upsilonUpperBlock 100000000 3456 17 = 1049817863 := upsilonUpperBlock_step b16 h3473
    have b18 : upsilonUpperBlock 100000000 3456 18 = 1049817863 := upsilonUpperBlock_step b17 h3474
    have b19 : upsilonUpperBlock 100000000 3456 19 = 1049817863 := upsilonUpperBlock_step b18 h3475
    have b20 : upsilonUpperBlock 100000000 3456 20 = 1049817863 := upsilonUpperBlock_step b19 h3476
    have b21 : upsilonUpperBlock 100000000 3456 21 = 1279447493 := upsilonUpperBlock_step b20 h3477
    have b22 : upsilonUpperBlock 100000000 3456 22 = 1279447493 := upsilonUpperBlock_step b21 h3478
    have b23 : upsilonUpperBlock 100000000 3456 23 = 1279447493 := upsilonUpperBlock_step b22 h3479
    have b24 : upsilonUpperBlock 100000000 3456 24 = 1279447493 := upsilonUpperBlock_step b23 h3480
    have b25 : upsilonUpperBlock 100000000 3456 25 = 1279447493 := upsilonUpperBlock_step b24 h3481
    have b26 : upsilonUpperBlock 100000000 3456 26 = 1279447493 := upsilonUpperBlock_step b25 h3482
    have b27 : upsilonUpperBlock 100000000 3456 27 = 1279447493 := upsilonUpperBlock_step b26 h3483
    have b28 : upsilonUpperBlock 100000000 3456 28 = 1279447493 := upsilonUpperBlock_step b27 h3484
    have b29 : upsilonUpperBlock 100000000 3456 29 = 1456634994 := upsilonUpperBlock_step b28 h3485
    have b30 : upsilonUpperBlock 100000000 3456 30 = 1456634994 := upsilonUpperBlock_step b29 h3486
    have b31 : upsilonUpperBlock 100000000 3456 31 = 1577394488 := upsilonUpperBlock_step b30 h3487
    have b32 : upsilonUpperBlock 100000000 3456 32 = 1577394488 := upsilonUpperBlock_step b31 h3488
    exact b32
  ·
    have h3489 : upsilonUpperTerm 100000000 3489 = 200344235 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3490 : upsilonUpperTerm 100000000 3490 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3491 : upsilonUpperTerm 100000000 3491 = 100057307 := by
      rw [upsilonUpperTerm_of_factors _ _ [3491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3492 : upsilonUpperTerm 100000000 3492 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3493 : upsilonUpperTerm 100000000 3493 = 133868809 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3494 : upsilonUpperTerm 100000000 3494 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3495 : upsilonUpperTerm 100000000 3495 = 302586207 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3496 : upsilonUpperTerm 100000000 3496 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3497 : upsilonUpperTerm 100000000 3497 = 117537314 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3498 : upsilonUpperTerm 100000000 3498 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3499 : upsilonUpperTerm 100000000 3499 = 100057176 := by
      rw [upsilonUpperTerm_of_factors _ _ [3499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3500 : upsilonUpperTerm 100000000 3500 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3501 : upsilonUpperTerm 100000000 3501 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3502 : upsilonUpperTerm 100000000 3502 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3503 : upsilonUpperTerm 100000000 3503 = 108571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3504 : upsilonUpperTerm 100000000 3504 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3505 : upsilonUpperTerm 100000000 3505 = 150428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3506 : upsilonUpperTerm 100000000 3506 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3507 : upsilonUpperTerm 100000000 3507 = 269879519 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3508 : upsilonUpperTerm 100000000 3508 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3509 : upsilonUpperTerm 100000000 3509 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3510 : upsilonUpperTerm 100000000 3510 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3511 : upsilonUpperTerm 100000000 3511 = 100056981 := by
      rw [upsilonUpperTerm_of_factors _ _ [3511] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3512 : upsilonUpperTerm 100000000 3512 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3513 : upsilonUpperTerm 100000000 3513 = 200341881 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1171] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3514 : upsilonUpperTerm 100000000 3514 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3515 : upsilonUpperTerm 100000000 3515 = 175925926 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3516 : upsilonUpperTerm 100000000 3516 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3517 : upsilonUpperTerm 100000000 3517 = 100056883 := by
      rw [upsilonUpperTerm_of_factors _ _ [3517] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3518 : upsilonUpperTerm 100000000 3518 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3519 : upsilonUpperTerm 100000000 3519 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3520 : upsilonUpperTerm 100000000 3520 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3488 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3488 1 = 200344235 := upsilonUpperBlock_step b0 h3489
    have b2 : upsilonUpperBlock 100000000 3488 2 = 200344235 := upsilonUpperBlock_step b1 h3490
    have b3 : upsilonUpperBlock 100000000 3488 3 = 300401542 := upsilonUpperBlock_step b2 h3491
    have b4 : upsilonUpperBlock 100000000 3488 4 = 300401542 := upsilonUpperBlock_step b3 h3492
    have b5 : upsilonUpperBlock 100000000 3488 5 = 434270351 := upsilonUpperBlock_step b4 h3493
    have b6 : upsilonUpperBlock 100000000 3488 6 = 434270351 := upsilonUpperBlock_step b5 h3494
    have b7 : upsilonUpperBlock 100000000 3488 7 = 736856558 := upsilonUpperBlock_step b6 h3495
    have b8 : upsilonUpperBlock 100000000 3488 8 = 736856558 := upsilonUpperBlock_step b7 h3496
    have b9 : upsilonUpperBlock 100000000 3488 9 = 854393872 := upsilonUpperBlock_step b8 h3497
    have b10 : upsilonUpperBlock 100000000 3488 10 = 854393872 := upsilonUpperBlock_step b9 h3498
    have b11 : upsilonUpperBlock 100000000 3488 11 = 954451048 := upsilonUpperBlock_step b10 h3499
    have b12 : upsilonUpperBlock 100000000 3488 12 = 954451048 := upsilonUpperBlock_step b11 h3500
    have b13 : upsilonUpperBlock 100000000 3488 13 = 954451048 := upsilonUpperBlock_step b12 h3501
    have b14 : upsilonUpperBlock 100000000 3488 14 = 954451048 := upsilonUpperBlock_step b13 h3502
    have b15 : upsilonUpperBlock 100000000 3488 15 = 1063022477 := upsilonUpperBlock_step b14 h3503
    have b16 : upsilonUpperBlock 100000000 3488 16 = 1063022477 := upsilonUpperBlock_step b15 h3504
    have b17 : upsilonUpperBlock 100000000 3488 17 = 1213451049 := upsilonUpperBlock_step b16 h3505
    have b18 : upsilonUpperBlock 100000000 3488 18 = 1213451049 := upsilonUpperBlock_step b17 h3506
    have b19 : upsilonUpperBlock 100000000 3488 19 = 1483330568 := upsilonUpperBlock_step b18 h3507
    have b20 : upsilonUpperBlock 100000000 3488 20 = 1483330568 := upsilonUpperBlock_step b19 h3508
    have b21 : upsilonUpperBlock 100000000 3488 21 = 1483330568 := upsilonUpperBlock_step b20 h3509
    have b22 : upsilonUpperBlock 100000000 3488 22 = 1483330568 := upsilonUpperBlock_step b21 h3510
    have b23 : upsilonUpperBlock 100000000 3488 23 = 1583387549 := upsilonUpperBlock_step b22 h3511
    have b24 : upsilonUpperBlock 100000000 3488 24 = 1583387549 := upsilonUpperBlock_step b23 h3512
    have b25 : upsilonUpperBlock 100000000 3488 25 = 1783729430 := upsilonUpperBlock_step b24 h3513
    have b26 : upsilonUpperBlock 100000000 3488 26 = 1783729430 := upsilonUpperBlock_step b25 h3514
    have b27 : upsilonUpperBlock 100000000 3488 27 = 1959655356 := upsilonUpperBlock_step b26 h3515
    have b28 : upsilonUpperBlock 100000000 3488 28 = 1959655356 := upsilonUpperBlock_step b27 h3516
    have b29 : upsilonUpperBlock 100000000 3488 29 = 2059712239 := upsilonUpperBlock_step b28 h3517
    have b30 : upsilonUpperBlock 100000000 3488 30 = 2059712239 := upsilonUpperBlock_step b29 h3518
    have b31 : upsilonUpperBlock 100000000 3488 31 = 2059712239 := upsilonUpperBlock_step b30 h3519
    have b32 : upsilonUpperBlock 100000000 3488 32 = 2059712239 := upsilonUpperBlock_step b31 h3520
    exact b32
  ·
    have h3521 : upsilonUpperTerm 100000000 3521 = 133864542 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3522 : upsilonUpperTerm 100000000 3522 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3523 : upsilonUpperTerm 100000000 3523 = 117530865 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3524 : upsilonUpperTerm 100000000 3524 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3525 : upsilonUpperTerm 100000000 3525 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3526 : upsilonUpperTerm 100000000 3526 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3527 : upsilonUpperTerm 100000000 3527 = 100056722 := by
      rw [upsilonUpperTerm_of_factors _ _ [3527] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3528 : upsilonUpperTerm 100000000 3528 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3529 : upsilonUpperTerm 100000000 3529 = 100056690 := by
      rw [upsilonUpperTerm_of_factors _ _ [3529] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3530 : upsilonUpperTerm 100000000 3530 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3531 : upsilonUpperTerm 100000000 3531 = 244528302 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3532 : upsilonUpperTerm 100000000 3532 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3533 : upsilonUpperTerm 100000000 3533 = 100056626 := by
      rw [upsilonUpperTerm_of_factors _ _ [3533] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3534 : upsilonUpperTerm 100000000 3534 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3535 : upsilonUpperTerm 100000000 3535 = 204000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3536 : upsilonUpperTerm 100000000 3536 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3537 : upsilonUpperTerm 100000000 3537 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3538 : upsilonUpperTerm 100000000 3538 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3539 : upsilonUpperTerm 100000000 3539 = 100056530 := by
      rw [upsilonUpperTerm_of_factors _ _ [3539] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3540 : upsilonUpperTerm 100000000 3540 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3541 : upsilonUpperTerm 100000000 3541 = 100056498 := by
      rw [upsilonUpperTerm_of_factors _ _ [3541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3542 : upsilonUpperTerm 100000000 3542 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3543 : upsilonUpperTerm 100000000 3543 = 200338984 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3544 : upsilonUpperTerm 100000000 3544 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3545 : upsilonUpperTerm 100000000 3545 = 150423729 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3546 : upsilonUpperTerm 100000000 3546 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3547 : upsilonUpperTerm 100000000 3547 = 100056402 := by
      rw [upsilonUpperTerm_of_factors _ _ [3547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3548 : upsilonUpperTerm 100000000 3548 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3549 : upsilonUpperTerm 100000000 3549 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3550 : upsilonUpperTerm 100000000 3550 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3551 : upsilonUpperTerm 100000000 3551 = 106993007 := by
      rw [upsilonUpperTerm_of_factors _ _ [53,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3552 : upsilonUpperTerm 100000000 3552 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3520 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3520 1 = 133864542 := upsilonUpperBlock_step b0 h3521
    have b2 : upsilonUpperBlock 100000000 3520 2 = 133864542 := upsilonUpperBlock_step b1 h3522
    have b3 : upsilonUpperBlock 100000000 3520 3 = 251395407 := upsilonUpperBlock_step b2 h3523
    have b4 : upsilonUpperBlock 100000000 3520 4 = 251395407 := upsilonUpperBlock_step b3 h3524
    have b5 : upsilonUpperBlock 100000000 3520 5 = 251395407 := upsilonUpperBlock_step b4 h3525
    have b6 : upsilonUpperBlock 100000000 3520 6 = 251395407 := upsilonUpperBlock_step b5 h3526
    have b7 : upsilonUpperBlock 100000000 3520 7 = 351452129 := upsilonUpperBlock_step b6 h3527
    have b8 : upsilonUpperBlock 100000000 3520 8 = 351452129 := upsilonUpperBlock_step b7 h3528
    have b9 : upsilonUpperBlock 100000000 3520 9 = 451508819 := upsilonUpperBlock_step b8 h3529
    have b10 : upsilonUpperBlock 100000000 3520 10 = 451508819 := upsilonUpperBlock_step b9 h3530
    have b11 : upsilonUpperBlock 100000000 3520 11 = 696037121 := upsilonUpperBlock_step b10 h3531
    have b12 : upsilonUpperBlock 100000000 3520 12 = 696037121 := upsilonUpperBlock_step b11 h3532
    have b13 : upsilonUpperBlock 100000000 3520 13 = 796093747 := upsilonUpperBlock_step b12 h3533
    have b14 : upsilonUpperBlock 100000000 3520 14 = 796093747 := upsilonUpperBlock_step b13 h3534
    have b15 : upsilonUpperBlock 100000000 3520 15 = 1000093748 := upsilonUpperBlock_step b14 h3535
    have b16 : upsilonUpperBlock 100000000 3520 16 = 1000093748 := upsilonUpperBlock_step b15 h3536
    have b17 : upsilonUpperBlock 100000000 3520 17 = 1000093748 := upsilonUpperBlock_step b16 h3537
    have b18 : upsilonUpperBlock 100000000 3520 18 = 1000093748 := upsilonUpperBlock_step b17 h3538
    have b19 : upsilonUpperBlock 100000000 3520 19 = 1100150278 := upsilonUpperBlock_step b18 h3539
    have b20 : upsilonUpperBlock 100000000 3520 20 = 1100150278 := upsilonUpperBlock_step b19 h3540
    have b21 : upsilonUpperBlock 100000000 3520 21 = 1200206776 := upsilonUpperBlock_step b20 h3541
    have b22 : upsilonUpperBlock 100000000 3520 22 = 1200206776 := upsilonUpperBlock_step b21 h3542
    have b23 : upsilonUpperBlock 100000000 3520 23 = 1400545760 := upsilonUpperBlock_step b22 h3543
    have b24 : upsilonUpperBlock 100000000 3520 24 = 1400545760 := upsilonUpperBlock_step b23 h3544
    have b25 : upsilonUpperBlock 100000000 3520 25 = 1550969489 := upsilonUpperBlock_step b24 h3545
    have b26 : upsilonUpperBlock 100000000 3520 26 = 1550969489 := upsilonUpperBlock_step b25 h3546
    have b27 : upsilonUpperBlock 100000000 3520 27 = 1651025891 := upsilonUpperBlock_step b26 h3547
    have b28 : upsilonUpperBlock 100000000 3520 28 = 1651025891 := upsilonUpperBlock_step b27 h3548
    have b29 : upsilonUpperBlock 100000000 3520 29 = 1651025891 := upsilonUpperBlock_step b28 h3549
    have b30 : upsilonUpperBlock 100000000 3520 30 = 1651025891 := upsilonUpperBlock_step b29 h3550
    have b31 : upsilonUpperBlock 100000000 3520 31 = 1758018898 := upsilonUpperBlock_step b30 h3551
    have b32 : upsilonUpperBlock 100000000 3520 32 = 1758018898 := upsilonUpperBlock_step b31 h3552
    exact b32

end Subcubic.UpsilonFinite
