import Subcubic.Wheel210UpsilonPrefixPart07

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_09 :
    wheelUpsilonUpperBlock 100000000 1344 32 = 639378868 ∧
    wheelUpsilonUpperBlock 100000000 1376 32 = 667985481 ∧
    wheelUpsilonUpperBlock 100000000 1408 32 = 834912815 ∧
    wheelUpsilonUpperBlock 100000000 1440 32 = 852587720 ∧
    wheelUpsilonUpperBlock 100000000 1472 32 = 714766763 ∧
    wheelUpsilonUpperBlock 100000000 1504 32 = 769788567 ∧
    wheelUpsilonUpperBlock 100000000 1536 32 = 724304283 ∧
    wheelUpsilonUpperBlock 100000000 1568 32 = 624909019 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1345 : wheelUpsilonUpperTerm 100000000 1345 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1346 : wheelUpsilonUpperTerm 100000000 1346 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1347 : wheelUpsilonUpperTerm 100000000 1347 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1348 : wheelUpsilonUpperTerm 100000000 1348 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1349 : wheelUpsilonUpperTerm 100000000 1349 = 114285715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1350 : wheelUpsilonUpperTerm 100000000 1350 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1351 : wheelUpsilonUpperTerm 100000000 1351 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1352 : wheelUpsilonUpperTerm 100000000 1352 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1353 : wheelUpsilonUpperTerm 100000000 1353 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1354 : wheelUpsilonUpperTerm 100000000 1354 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1355 : wheelUpsilonUpperTerm 100000000 1355 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1356 : wheelUpsilonUpperTerm 100000000 1356 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1357 : wheelUpsilonUpperTerm 100000000 1357 = 112852665 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1358 : wheelUpsilonUpperTerm 100000000 1358 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1359 : wheelUpsilonUpperTerm 100000000 1359 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1360 : wheelUpsilonUpperTerm 100000000 1360 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1361 : wheelUpsilonUpperTerm 100000000 1361 = 100147059 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1361] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1362 : wheelUpsilonUpperTerm 100000000 1362 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1363 : wheelUpsilonUpperTerm 100000000 1363 = 111801243 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1364 : wheelUpsilonUpperTerm 100000000 1364 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1365 : wheelUpsilonUpperTerm 100000000 1365 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1366 : wheelUpsilonUpperTerm 100000000 1366 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1367 : wheelUpsilonUpperTerm 100000000 1367 = 100146413 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1368 : wheelUpsilonUpperTerm 100000000 1368 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1369 : wheelUpsilonUpperTerm 100000000 1369 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1370 : wheelUpsilonUpperTerm 100000000 1370 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1371 : wheelUpsilonUpperTerm 100000000 1371 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1372 : wheelUpsilonUpperTerm 100000000 1372 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1373 : wheelUpsilonUpperTerm 100000000 1373 = 100145773 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1374 : wheelUpsilonUpperTerm 100000000 1374 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1375 : wheelUpsilonUpperTerm 100000000 1375 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1376 : wheelUpsilonUpperTerm 100000000 1376 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1344 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1344 1 = 0 := wheelUpsilonUpperBlock_step b0 h1345
    have b2 : wheelUpsilonUpperBlock 100000000 1344 2 = 0 := wheelUpsilonUpperBlock_step b1 h1346
    have b3 : wheelUpsilonUpperBlock 100000000 1344 3 = 0 := wheelUpsilonUpperBlock_step b2 h1347
    have b4 : wheelUpsilonUpperBlock 100000000 1344 4 = 0 := wheelUpsilonUpperBlock_step b3 h1348
    have b5 : wheelUpsilonUpperBlock 100000000 1344 5 = 114285715 := wheelUpsilonUpperBlock_step b4 h1349
    have b6 : wheelUpsilonUpperBlock 100000000 1344 6 = 114285715 := wheelUpsilonUpperBlock_step b5 h1350
    have b7 : wheelUpsilonUpperBlock 100000000 1344 7 = 114285715 := wheelUpsilonUpperBlock_step b6 h1351
    have b8 : wheelUpsilonUpperBlock 100000000 1344 8 = 114285715 := wheelUpsilonUpperBlock_step b7 h1352
    have b9 : wheelUpsilonUpperBlock 100000000 1344 9 = 114285715 := wheelUpsilonUpperBlock_step b8 h1353
    have b10 : wheelUpsilonUpperBlock 100000000 1344 10 = 114285715 := wheelUpsilonUpperBlock_step b9 h1354
    have b11 : wheelUpsilonUpperBlock 100000000 1344 11 = 114285715 := wheelUpsilonUpperBlock_step b10 h1355
    have b12 : wheelUpsilonUpperBlock 100000000 1344 12 = 114285715 := wheelUpsilonUpperBlock_step b11 h1356
    have b13 : wheelUpsilonUpperBlock 100000000 1344 13 = 227138380 := wheelUpsilonUpperBlock_step b12 h1357
    have b14 : wheelUpsilonUpperBlock 100000000 1344 14 = 227138380 := wheelUpsilonUpperBlock_step b13 h1358
    have b15 : wheelUpsilonUpperBlock 100000000 1344 15 = 227138380 := wheelUpsilonUpperBlock_step b14 h1359
    have b16 : wheelUpsilonUpperBlock 100000000 1344 16 = 227138380 := wheelUpsilonUpperBlock_step b15 h1360
    have b17 : wheelUpsilonUpperBlock 100000000 1344 17 = 327285439 := wheelUpsilonUpperBlock_step b16 h1361
    have b18 : wheelUpsilonUpperBlock 100000000 1344 18 = 327285439 := wheelUpsilonUpperBlock_step b17 h1362
    have b19 : wheelUpsilonUpperBlock 100000000 1344 19 = 439086682 := wheelUpsilonUpperBlock_step b18 h1363
    have b20 : wheelUpsilonUpperBlock 100000000 1344 20 = 439086682 := wheelUpsilonUpperBlock_step b19 h1364
    have b21 : wheelUpsilonUpperBlock 100000000 1344 21 = 439086682 := wheelUpsilonUpperBlock_step b20 h1365
    have b22 : wheelUpsilonUpperBlock 100000000 1344 22 = 439086682 := wheelUpsilonUpperBlock_step b21 h1366
    have b23 : wheelUpsilonUpperBlock 100000000 1344 23 = 539233095 := wheelUpsilonUpperBlock_step b22 h1367
    have b24 : wheelUpsilonUpperBlock 100000000 1344 24 = 539233095 := wheelUpsilonUpperBlock_step b23 h1368
    have b25 : wheelUpsilonUpperBlock 100000000 1344 25 = 539233095 := wheelUpsilonUpperBlock_step b24 h1369
    have b26 : wheelUpsilonUpperBlock 100000000 1344 26 = 539233095 := wheelUpsilonUpperBlock_step b25 h1370
    have b27 : wheelUpsilonUpperBlock 100000000 1344 27 = 539233095 := wheelUpsilonUpperBlock_step b26 h1371
    have b28 : wheelUpsilonUpperBlock 100000000 1344 28 = 539233095 := wheelUpsilonUpperBlock_step b27 h1372
    have b29 : wheelUpsilonUpperBlock 100000000 1344 29 = 639378868 := wheelUpsilonUpperBlock_step b28 h1373
    have b30 : wheelUpsilonUpperBlock 100000000 1344 30 = 639378868 := wheelUpsilonUpperBlock_step b29 h1374
    have b31 : wheelUpsilonUpperBlock 100000000 1344 31 = 639378868 := wheelUpsilonUpperBlock_step b30 h1375
    have b32 : wheelUpsilonUpperBlock 100000000 1344 32 = 639378868 := wheelUpsilonUpperBlock_step b31 h1376
    exact b32
  ·
    have h1377 : wheelUpsilonUpperTerm 100000000 1377 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1378 : wheelUpsilonUpperTerm 100000000 1378 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1379 : wheelUpsilonUpperTerm 100000000 1379 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1380 : wheelUpsilonUpperTerm 100000000 1380 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1381 : wheelUpsilonUpperTerm 100000000 1381 = 100144928 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1382 : wheelUpsilonUpperTerm 100000000 1382 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1383 : wheelUpsilonUpperTerm 100000000 1383 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1384 : wheelUpsilonUpperTerm 100000000 1384 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1385 : wheelUpsilonUpperTerm 100000000 1385 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1386 : wheelUpsilonUpperTerm 100000000 1386 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1387 : wheelUpsilonUpperTerm 100000000 1387 = 114197531 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1388 : wheelUpsilonUpperTerm 100000000 1388 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1389 : wheelUpsilonUpperTerm 100000000 1389 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1390 : wheelUpsilonUpperTerm 100000000 1390 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1391 : wheelUpsilonUpperTerm 100000000 1391 = 118867925 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1392 : wheelUpsilonUpperTerm 100000000 1392 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1393 : wheelUpsilonUpperTerm 100000000 1393 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1394 : wheelUpsilonUpperTerm 100000000 1394 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1395 : wheelUpsilonUpperTerm 100000000 1395 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1396 : wheelUpsilonUpperTerm 100000000 1396 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1397 : wheelUpsilonUpperTerm 100000000 1397 = 121904762 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1398 : wheelUpsilonUpperTerm 100000000 1398 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1399 : wheelUpsilonUpperTerm 100000000 1399 = 100143062 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1400 : wheelUpsilonUpperTerm 100000000 1400 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1401 : wheelUpsilonUpperTerm 100000000 1401 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1402 : wheelUpsilonUpperTerm 100000000 1402 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1403 : wheelUpsilonUpperTerm 100000000 1403 = 112727273 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1404 : wheelUpsilonUpperTerm 100000000 1404 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1405 : wheelUpsilonUpperTerm 100000000 1405 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1406 : wheelUpsilonUpperTerm 100000000 1406 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1407 : wheelUpsilonUpperTerm 100000000 1407 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1408 : wheelUpsilonUpperTerm 100000000 1408 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1376 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1376 1 = 0 := wheelUpsilonUpperBlock_step b0 h1377
    have b2 : wheelUpsilonUpperBlock 100000000 1376 2 = 0 := wheelUpsilonUpperBlock_step b1 h1378
    have b3 : wheelUpsilonUpperBlock 100000000 1376 3 = 0 := wheelUpsilonUpperBlock_step b2 h1379
    have b4 : wheelUpsilonUpperBlock 100000000 1376 4 = 0 := wheelUpsilonUpperBlock_step b3 h1380
    have b5 : wheelUpsilonUpperBlock 100000000 1376 5 = 100144928 := wheelUpsilonUpperBlock_step b4 h1381
    have b6 : wheelUpsilonUpperBlock 100000000 1376 6 = 100144928 := wheelUpsilonUpperBlock_step b5 h1382
    have b7 : wheelUpsilonUpperBlock 100000000 1376 7 = 100144928 := wheelUpsilonUpperBlock_step b6 h1383
    have b8 : wheelUpsilonUpperBlock 100000000 1376 8 = 100144928 := wheelUpsilonUpperBlock_step b7 h1384
    have b9 : wheelUpsilonUpperBlock 100000000 1376 9 = 100144928 := wheelUpsilonUpperBlock_step b8 h1385
    have b10 : wheelUpsilonUpperBlock 100000000 1376 10 = 100144928 := wheelUpsilonUpperBlock_step b9 h1386
    have b11 : wheelUpsilonUpperBlock 100000000 1376 11 = 214342459 := wheelUpsilonUpperBlock_step b10 h1387
    have b12 : wheelUpsilonUpperBlock 100000000 1376 12 = 214342459 := wheelUpsilonUpperBlock_step b11 h1388
    have b13 : wheelUpsilonUpperBlock 100000000 1376 13 = 214342459 := wheelUpsilonUpperBlock_step b12 h1389
    have b14 : wheelUpsilonUpperBlock 100000000 1376 14 = 214342459 := wheelUpsilonUpperBlock_step b13 h1390
    have b15 : wheelUpsilonUpperBlock 100000000 1376 15 = 333210384 := wheelUpsilonUpperBlock_step b14 h1391
    have b16 : wheelUpsilonUpperBlock 100000000 1376 16 = 333210384 := wheelUpsilonUpperBlock_step b15 h1392
    have b17 : wheelUpsilonUpperBlock 100000000 1376 17 = 333210384 := wheelUpsilonUpperBlock_step b16 h1393
    have b18 : wheelUpsilonUpperBlock 100000000 1376 18 = 333210384 := wheelUpsilonUpperBlock_step b17 h1394
    have b19 : wheelUpsilonUpperBlock 100000000 1376 19 = 333210384 := wheelUpsilonUpperBlock_step b18 h1395
    have b20 : wheelUpsilonUpperBlock 100000000 1376 20 = 333210384 := wheelUpsilonUpperBlock_step b19 h1396
    have b21 : wheelUpsilonUpperBlock 100000000 1376 21 = 455115146 := wheelUpsilonUpperBlock_step b20 h1397
    have b22 : wheelUpsilonUpperBlock 100000000 1376 22 = 455115146 := wheelUpsilonUpperBlock_step b21 h1398
    have b23 : wheelUpsilonUpperBlock 100000000 1376 23 = 555258208 := wheelUpsilonUpperBlock_step b22 h1399
    have b24 : wheelUpsilonUpperBlock 100000000 1376 24 = 555258208 := wheelUpsilonUpperBlock_step b23 h1400
    have b25 : wheelUpsilonUpperBlock 100000000 1376 25 = 555258208 := wheelUpsilonUpperBlock_step b24 h1401
    have b26 : wheelUpsilonUpperBlock 100000000 1376 26 = 555258208 := wheelUpsilonUpperBlock_step b25 h1402
    have b27 : wheelUpsilonUpperBlock 100000000 1376 27 = 667985481 := wheelUpsilonUpperBlock_step b26 h1403
    have b28 : wheelUpsilonUpperBlock 100000000 1376 28 = 667985481 := wheelUpsilonUpperBlock_step b27 h1404
    have b29 : wheelUpsilonUpperBlock 100000000 1376 29 = 667985481 := wheelUpsilonUpperBlock_step b28 h1405
    have b30 : wheelUpsilonUpperBlock 100000000 1376 30 = 667985481 := wheelUpsilonUpperBlock_step b29 h1406
    have b31 : wheelUpsilonUpperBlock 100000000 1376 31 = 667985481 := wheelUpsilonUpperBlock_step b30 h1407
    have b32 : wheelUpsilonUpperBlock 100000000 1376 32 = 667985481 := wheelUpsilonUpperBlock_step b31 h1408
    exact b32
  ·
    have h1409 : wheelUpsilonUpperTerm 100000000 1409 = 100142046 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1410 : wheelUpsilonUpperTerm 100000000 1410 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1411 : wheelUpsilonUpperTerm 100000000 1411 = 115243903 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1412 : wheelUpsilonUpperTerm 100000000 1412 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1413 : wheelUpsilonUpperTerm 100000000 1413 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1414 : wheelUpsilonUpperTerm 100000000 1414 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1415 : wheelUpsilonUpperTerm 100000000 1415 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1416 : wheelUpsilonUpperTerm 100000000 1416 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1417 : wheelUpsilonUpperTerm 100000000 1417 = 118827161 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1418 : wheelUpsilonUpperTerm 100000000 1418 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1419 : wheelUpsilonUpperTerm 100000000 1419 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1420 : wheelUpsilonUpperTerm 100000000 1420 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1421 : wheelUpsilonUpperTerm 100000000 1421 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1422 : wheelUpsilonUpperTerm 100000000 1422 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1423 : wheelUpsilonUpperTerm 100000000 1423 = 100140647 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1424 : wheelUpsilonUpperTerm 100000000 1424 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1425 : wheelUpsilonUpperTerm 100000000 1425 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1426 : wheelUpsilonUpperTerm 100000000 1426 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1427 : wheelUpsilonUpperTerm 100000000 1427 = 100140253 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1427] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1428 : wheelUpsilonUpperTerm 100000000 1428 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1429 : wheelUpsilonUpperTerm 100000000 1429 = 100140057 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1429] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1430 : wheelUpsilonUpperTerm 100000000 1430 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1431 : wheelUpsilonUpperTerm 100000000 1431 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1432 : wheelUpsilonUpperTerm 100000000 1432 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1433 : wheelUpsilonUpperTerm 100000000 1433 = 100139665 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1434 : wheelUpsilonUpperTerm 100000000 1434 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1435 : wheelUpsilonUpperTerm 100000000 1435 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1436 : wheelUpsilonUpperTerm 100000000 1436 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1437 : wheelUpsilonUpperTerm 100000000 1437 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1438 : wheelUpsilonUpperTerm 100000000 1438 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1439 : wheelUpsilonUpperTerm 100000000 1439 = 100139083 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1440 : wheelUpsilonUpperTerm 100000000 1440 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1408 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1408 1 = 100142046 := wheelUpsilonUpperBlock_step b0 h1409
    have b2 : wheelUpsilonUpperBlock 100000000 1408 2 = 100142046 := wheelUpsilonUpperBlock_step b1 h1410
    have b3 : wheelUpsilonUpperBlock 100000000 1408 3 = 215385949 := wheelUpsilonUpperBlock_step b2 h1411
    have b4 : wheelUpsilonUpperBlock 100000000 1408 4 = 215385949 := wheelUpsilonUpperBlock_step b3 h1412
    have b5 : wheelUpsilonUpperBlock 100000000 1408 5 = 215385949 := wheelUpsilonUpperBlock_step b4 h1413
    have b6 : wheelUpsilonUpperBlock 100000000 1408 6 = 215385949 := wheelUpsilonUpperBlock_step b5 h1414
    have b7 : wheelUpsilonUpperBlock 100000000 1408 7 = 215385949 := wheelUpsilonUpperBlock_step b6 h1415
    have b8 : wheelUpsilonUpperBlock 100000000 1408 8 = 215385949 := wheelUpsilonUpperBlock_step b7 h1416
    have b9 : wheelUpsilonUpperBlock 100000000 1408 9 = 334213110 := wheelUpsilonUpperBlock_step b8 h1417
    have b10 : wheelUpsilonUpperBlock 100000000 1408 10 = 334213110 := wheelUpsilonUpperBlock_step b9 h1418
    have b11 : wheelUpsilonUpperBlock 100000000 1408 11 = 334213110 := wheelUpsilonUpperBlock_step b10 h1419
    have b12 : wheelUpsilonUpperBlock 100000000 1408 12 = 334213110 := wheelUpsilonUpperBlock_step b11 h1420
    have b13 : wheelUpsilonUpperBlock 100000000 1408 13 = 334213110 := wheelUpsilonUpperBlock_step b12 h1421
    have b14 : wheelUpsilonUpperBlock 100000000 1408 14 = 334213110 := wheelUpsilonUpperBlock_step b13 h1422
    have b15 : wheelUpsilonUpperBlock 100000000 1408 15 = 434353757 := wheelUpsilonUpperBlock_step b14 h1423
    have b16 : wheelUpsilonUpperBlock 100000000 1408 16 = 434353757 := wheelUpsilonUpperBlock_step b15 h1424
    have b17 : wheelUpsilonUpperBlock 100000000 1408 17 = 434353757 := wheelUpsilonUpperBlock_step b16 h1425
    have b18 : wheelUpsilonUpperBlock 100000000 1408 18 = 434353757 := wheelUpsilonUpperBlock_step b17 h1426
    have b19 : wheelUpsilonUpperBlock 100000000 1408 19 = 534494010 := wheelUpsilonUpperBlock_step b18 h1427
    have b20 : wheelUpsilonUpperBlock 100000000 1408 20 = 534494010 := wheelUpsilonUpperBlock_step b19 h1428
    have b21 : wheelUpsilonUpperBlock 100000000 1408 21 = 634634067 := wheelUpsilonUpperBlock_step b20 h1429
    have b22 : wheelUpsilonUpperBlock 100000000 1408 22 = 634634067 := wheelUpsilonUpperBlock_step b21 h1430
    have b23 : wheelUpsilonUpperBlock 100000000 1408 23 = 634634067 := wheelUpsilonUpperBlock_step b22 h1431
    have b24 : wheelUpsilonUpperBlock 100000000 1408 24 = 634634067 := wheelUpsilonUpperBlock_step b23 h1432
    have b25 : wheelUpsilonUpperBlock 100000000 1408 25 = 734773732 := wheelUpsilonUpperBlock_step b24 h1433
    have b26 : wheelUpsilonUpperBlock 100000000 1408 26 = 734773732 := wheelUpsilonUpperBlock_step b25 h1434
    have b27 : wheelUpsilonUpperBlock 100000000 1408 27 = 734773732 := wheelUpsilonUpperBlock_step b26 h1435
    have b28 : wheelUpsilonUpperBlock 100000000 1408 28 = 734773732 := wheelUpsilonUpperBlock_step b27 h1436
    have b29 : wheelUpsilonUpperBlock 100000000 1408 29 = 734773732 := wheelUpsilonUpperBlock_step b28 h1437
    have b30 : wheelUpsilonUpperBlock 100000000 1408 30 = 734773732 := wheelUpsilonUpperBlock_step b29 h1438
    have b31 : wheelUpsilonUpperBlock 100000000 1408 31 = 834912815 := wheelUpsilonUpperBlock_step b30 h1439
    have b32 : wheelUpsilonUpperBlock 100000000 1408 32 = 834912815 := wheelUpsilonUpperBlock_step b31 h1440
    exact b32
  ·
    have h1441 : wheelUpsilonUpperTerm 100000000 1441 = 121846154 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1442 : wheelUpsilonUpperTerm 100000000 1442 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1443 : wheelUpsilonUpperTerm 100000000 1443 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1444 : wheelUpsilonUpperTerm 100000000 1444 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1445 : wheelUpsilonUpperTerm 100000000 1445 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1446 : wheelUpsilonUpperTerm 100000000 1446 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1447 : wheelUpsilonUpperTerm 100000000 1447 = 100138313 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1448 : wheelUpsilonUpperTerm 100000000 1448 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1449 : wheelUpsilonUpperTerm 100000000 1449 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1450 : wheelUpsilonUpperTerm 100000000 1450 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1451 : wheelUpsilonUpperTerm 100000000 1451 = 100137932 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1451] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1452 : wheelUpsilonUpperTerm 100000000 1452 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1453 : wheelUpsilonUpperTerm 100000000 1453 = 100137742 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1453] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1454 : wheelUpsilonUpperTerm 100000000 1454 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1455 : wheelUpsilonUpperTerm 100000000 1455 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1456 : wheelUpsilonUpperTerm 100000000 1456 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1457 : wheelUpsilonUpperTerm 100000000 1457 = 111304348 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1458 : wheelUpsilonUpperTerm 100000000 1458 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1459 : wheelUpsilonUpperTerm 100000000 1459 = 100137175 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1460 : wheelUpsilonUpperTerm 100000000 1460 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1461 : wheelUpsilonUpperTerm 100000000 1461 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1462 : wheelUpsilonUpperTerm 100000000 1462 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1463 : wheelUpsilonUpperTerm 100000000 1463 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1464 : wheelUpsilonUpperTerm 100000000 1464 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1465 : wheelUpsilonUpperTerm 100000000 1465 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1466 : wheelUpsilonUpperTerm 100000000 1466 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1467 : wheelUpsilonUpperTerm 100000000 1467 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1468 : wheelUpsilonUpperTerm 100000000 1468 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1469 : wheelUpsilonUpperTerm 100000000 1469 = 118750001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1470 : wheelUpsilonUpperTerm 100000000 1470 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1471 : wheelUpsilonUpperTerm 100000000 1471 = 100136055 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1471] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1472 : wheelUpsilonUpperTerm 100000000 1472 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1440 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1440 1 = 121846154 := wheelUpsilonUpperBlock_step b0 h1441
    have b2 : wheelUpsilonUpperBlock 100000000 1440 2 = 121846154 := wheelUpsilonUpperBlock_step b1 h1442
    have b3 : wheelUpsilonUpperBlock 100000000 1440 3 = 121846154 := wheelUpsilonUpperBlock_step b2 h1443
    have b4 : wheelUpsilonUpperBlock 100000000 1440 4 = 121846154 := wheelUpsilonUpperBlock_step b3 h1444
    have b5 : wheelUpsilonUpperBlock 100000000 1440 5 = 121846154 := wheelUpsilonUpperBlock_step b4 h1445
    have b6 : wheelUpsilonUpperBlock 100000000 1440 6 = 121846154 := wheelUpsilonUpperBlock_step b5 h1446
    have b7 : wheelUpsilonUpperBlock 100000000 1440 7 = 221984467 := wheelUpsilonUpperBlock_step b6 h1447
    have b8 : wheelUpsilonUpperBlock 100000000 1440 8 = 221984467 := wheelUpsilonUpperBlock_step b7 h1448
    have b9 : wheelUpsilonUpperBlock 100000000 1440 9 = 221984467 := wheelUpsilonUpperBlock_step b8 h1449
    have b10 : wheelUpsilonUpperBlock 100000000 1440 10 = 221984467 := wheelUpsilonUpperBlock_step b9 h1450
    have b11 : wheelUpsilonUpperBlock 100000000 1440 11 = 322122399 := wheelUpsilonUpperBlock_step b10 h1451
    have b12 : wheelUpsilonUpperBlock 100000000 1440 12 = 322122399 := wheelUpsilonUpperBlock_step b11 h1452
    have b13 : wheelUpsilonUpperBlock 100000000 1440 13 = 422260141 := wheelUpsilonUpperBlock_step b12 h1453
    have b14 : wheelUpsilonUpperBlock 100000000 1440 14 = 422260141 := wheelUpsilonUpperBlock_step b13 h1454
    have b15 : wheelUpsilonUpperBlock 100000000 1440 15 = 422260141 := wheelUpsilonUpperBlock_step b14 h1455
    have b16 : wheelUpsilonUpperBlock 100000000 1440 16 = 422260141 := wheelUpsilonUpperBlock_step b15 h1456
    have b17 : wheelUpsilonUpperBlock 100000000 1440 17 = 533564489 := wheelUpsilonUpperBlock_step b16 h1457
    have b18 : wheelUpsilonUpperBlock 100000000 1440 18 = 533564489 := wheelUpsilonUpperBlock_step b17 h1458
    have b19 : wheelUpsilonUpperBlock 100000000 1440 19 = 633701664 := wheelUpsilonUpperBlock_step b18 h1459
    have b20 : wheelUpsilonUpperBlock 100000000 1440 20 = 633701664 := wheelUpsilonUpperBlock_step b19 h1460
    have b21 : wheelUpsilonUpperBlock 100000000 1440 21 = 633701664 := wheelUpsilonUpperBlock_step b20 h1461
    have b22 : wheelUpsilonUpperBlock 100000000 1440 22 = 633701664 := wheelUpsilonUpperBlock_step b21 h1462
    have b23 : wheelUpsilonUpperBlock 100000000 1440 23 = 633701664 := wheelUpsilonUpperBlock_step b22 h1463
    have b24 : wheelUpsilonUpperBlock 100000000 1440 24 = 633701664 := wheelUpsilonUpperBlock_step b23 h1464
    have b25 : wheelUpsilonUpperBlock 100000000 1440 25 = 633701664 := wheelUpsilonUpperBlock_step b24 h1465
    have b26 : wheelUpsilonUpperBlock 100000000 1440 26 = 633701664 := wheelUpsilonUpperBlock_step b25 h1466
    have b27 : wheelUpsilonUpperBlock 100000000 1440 27 = 633701664 := wheelUpsilonUpperBlock_step b26 h1467
    have b28 : wheelUpsilonUpperBlock 100000000 1440 28 = 633701664 := wheelUpsilonUpperBlock_step b27 h1468
    have b29 : wheelUpsilonUpperBlock 100000000 1440 29 = 752451665 := wheelUpsilonUpperBlock_step b28 h1469
    have b30 : wheelUpsilonUpperBlock 100000000 1440 30 = 752451665 := wheelUpsilonUpperBlock_step b29 h1470
    have b31 : wheelUpsilonUpperBlock 100000000 1440 31 = 852587720 := wheelUpsilonUpperBlock_step b30 h1471
    have b32 : wheelUpsilonUpperBlock 100000000 1440 32 = 852587720 := wheelUpsilonUpperBlock_step b31 h1472
    exact b32
  ·
    have h1473 : wheelUpsilonUpperTerm 100000000 1473 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1474 : wheelUpsilonUpperTerm 100000000 1474 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1475 : wheelUpsilonUpperTerm 100000000 1475 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1476 : wheelUpsilonUpperTerm 100000000 1476 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1477 : wheelUpsilonUpperTerm 100000000 1477 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1478 : wheelUpsilonUpperTerm 100000000 1478 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1479 : wheelUpsilonUpperTerm 100000000 1479 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1480 : wheelUpsilonUpperTerm 100000000 1480 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1481 : wheelUpsilonUpperTerm 100000000 1481 = 100135136 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1481] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1482 : wheelUpsilonUpperTerm 100000000 1482 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1483 : wheelUpsilonUpperTerm 100000000 1483 = 100134953 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1483] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1484 : wheelUpsilonUpperTerm 100000000 1484 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1485 : wheelUpsilonUpperTerm 100000000 1485 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1486 : wheelUpsilonUpperTerm 100000000 1486 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1487 : wheelUpsilonUpperTerm 100000000 1487 = 100134590 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1488 : wheelUpsilonUpperTerm 100000000 1488 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1489 : wheelUpsilonUpperTerm 100000000 1489 = 100134409 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1489] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1490 : wheelUpsilonUpperTerm 100000000 1490 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1491 : wheelUpsilonUpperTerm 100000000 1491 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1492 : wheelUpsilonUpperTerm 100000000 1492 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1493 : wheelUpsilonUpperTerm 100000000 1493 = 100134049 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1493] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1494 : wheelUpsilonUpperTerm 100000000 1494 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1495 : wheelUpsilonUpperTerm 100000000 1495 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1496 : wheelUpsilonUpperTerm 100000000 1496 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1497 : wheelUpsilonUpperTerm 100000000 1497 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1498 : wheelUpsilonUpperTerm 100000000 1498 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1499 : wheelUpsilonUpperTerm 100000000 1499 = 100133512 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1500 : wheelUpsilonUpperTerm 100000000 1500 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1501 : wheelUpsilonUpperTerm 100000000 1501 = 113960114 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1502 : wheelUpsilonUpperTerm 100000000 1502 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1503 : wheelUpsilonUpperTerm 100000000 1503 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1504 : wheelUpsilonUpperTerm 100000000 1504 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1472 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1472 1 = 0 := wheelUpsilonUpperBlock_step b0 h1473
    have b2 : wheelUpsilonUpperBlock 100000000 1472 2 = 0 := wheelUpsilonUpperBlock_step b1 h1474
    have b3 : wheelUpsilonUpperBlock 100000000 1472 3 = 0 := wheelUpsilonUpperBlock_step b2 h1475
    have b4 : wheelUpsilonUpperBlock 100000000 1472 4 = 0 := wheelUpsilonUpperBlock_step b3 h1476
    have b5 : wheelUpsilonUpperBlock 100000000 1472 5 = 0 := wheelUpsilonUpperBlock_step b4 h1477
    have b6 : wheelUpsilonUpperBlock 100000000 1472 6 = 0 := wheelUpsilonUpperBlock_step b5 h1478
    have b7 : wheelUpsilonUpperBlock 100000000 1472 7 = 0 := wheelUpsilonUpperBlock_step b6 h1479
    have b8 : wheelUpsilonUpperBlock 100000000 1472 8 = 0 := wheelUpsilonUpperBlock_step b7 h1480
    have b9 : wheelUpsilonUpperBlock 100000000 1472 9 = 100135136 := wheelUpsilonUpperBlock_step b8 h1481
    have b10 : wheelUpsilonUpperBlock 100000000 1472 10 = 100135136 := wheelUpsilonUpperBlock_step b9 h1482
    have b11 : wheelUpsilonUpperBlock 100000000 1472 11 = 200270089 := wheelUpsilonUpperBlock_step b10 h1483
    have b12 : wheelUpsilonUpperBlock 100000000 1472 12 = 200270089 := wheelUpsilonUpperBlock_step b11 h1484
    have b13 : wheelUpsilonUpperBlock 100000000 1472 13 = 200270089 := wheelUpsilonUpperBlock_step b12 h1485
    have b14 : wheelUpsilonUpperBlock 100000000 1472 14 = 200270089 := wheelUpsilonUpperBlock_step b13 h1486
    have b15 : wheelUpsilonUpperBlock 100000000 1472 15 = 300404679 := wheelUpsilonUpperBlock_step b14 h1487
    have b16 : wheelUpsilonUpperBlock 100000000 1472 16 = 300404679 := wheelUpsilonUpperBlock_step b15 h1488
    have b17 : wheelUpsilonUpperBlock 100000000 1472 17 = 400539088 := wheelUpsilonUpperBlock_step b16 h1489
    have b18 : wheelUpsilonUpperBlock 100000000 1472 18 = 400539088 := wheelUpsilonUpperBlock_step b17 h1490
    have b19 : wheelUpsilonUpperBlock 100000000 1472 19 = 400539088 := wheelUpsilonUpperBlock_step b18 h1491
    have b20 : wheelUpsilonUpperBlock 100000000 1472 20 = 400539088 := wheelUpsilonUpperBlock_step b19 h1492
    have b21 : wheelUpsilonUpperBlock 100000000 1472 21 = 500673137 := wheelUpsilonUpperBlock_step b20 h1493
    have b22 : wheelUpsilonUpperBlock 100000000 1472 22 = 500673137 := wheelUpsilonUpperBlock_step b21 h1494
    have b23 : wheelUpsilonUpperBlock 100000000 1472 23 = 500673137 := wheelUpsilonUpperBlock_step b22 h1495
    have b24 : wheelUpsilonUpperBlock 100000000 1472 24 = 500673137 := wheelUpsilonUpperBlock_step b23 h1496
    have b25 : wheelUpsilonUpperBlock 100000000 1472 25 = 500673137 := wheelUpsilonUpperBlock_step b24 h1497
    have b26 : wheelUpsilonUpperBlock 100000000 1472 26 = 500673137 := wheelUpsilonUpperBlock_step b25 h1498
    have b27 : wheelUpsilonUpperBlock 100000000 1472 27 = 600806649 := wheelUpsilonUpperBlock_step b26 h1499
    have b28 : wheelUpsilonUpperBlock 100000000 1472 28 = 600806649 := wheelUpsilonUpperBlock_step b27 h1500
    have b29 : wheelUpsilonUpperBlock 100000000 1472 29 = 714766763 := wheelUpsilonUpperBlock_step b28 h1501
    have b30 : wheelUpsilonUpperBlock 100000000 1472 30 = 714766763 := wheelUpsilonUpperBlock_step b29 h1502
    have b31 : wheelUpsilonUpperBlock 100000000 1472 31 = 714766763 := wheelUpsilonUpperBlock_step b30 h1503
    have b32 : wheelUpsilonUpperBlock 100000000 1472 32 = 714766763 := wheelUpsilonUpperBlock_step b31 h1504
    exact b32
  ·
    have h1505 : wheelUpsilonUpperTerm 100000000 1505 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1506 : wheelUpsilonUpperTerm 100000000 1506 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1507 : wheelUpsilonUpperTerm 100000000 1507 = 121764706 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1508 : wheelUpsilonUpperTerm 100000000 1508 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1509 : wheelUpsilonUpperTerm 100000000 1509 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1510 : wheelUpsilonUpperTerm 100000000 1510 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1511 : wheelUpsilonUpperTerm 100000000 1511 = 100132451 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1511] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1512 : wheelUpsilonUpperTerm 100000000 1512 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1513 : wheelUpsilonUpperTerm 100000000 1513 = 115056819 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1514 : wheelUpsilonUpperTerm 100000000 1514 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1515 : wheelUpsilonUpperTerm 100000000 1515 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1516 : wheelUpsilonUpperTerm 100000000 1516 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1517 : wheelUpsilonUpperTerm 100000000 1517 = 110833334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1518 : wheelUpsilonUpperTerm 100000000 1518 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1519 : wheelUpsilonUpperTerm 100000000 1519 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1520 : wheelUpsilonUpperTerm 100000000 1520 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1521 : wheelUpsilonUpperTerm 100000000 1521 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1522 : wheelUpsilonUpperTerm 100000000 1522 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1523 : wheelUpsilonUpperTerm 100000000 1523 = 100131407 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1524 : wheelUpsilonUpperTerm 100000000 1524 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1525 : wheelUpsilonUpperTerm 100000000 1525 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1526 : wheelUpsilonUpperTerm 100000000 1526 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1527 : wheelUpsilonUpperTerm 100000000 1527 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1528 : wheelUpsilonUpperTerm 100000000 1528 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1529 : wheelUpsilonUpperTerm 100000000 1529 = 121739131 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1530 : wheelUpsilonUpperTerm 100000000 1530 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1531 : wheelUpsilonUpperTerm 100000000 1531 = 100130719 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1531] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1532 : wheelUpsilonUpperTerm 100000000 1532 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1533 : wheelUpsilonUpperTerm 100000000 1533 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1534 : wheelUpsilonUpperTerm 100000000 1534 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1535 : wheelUpsilonUpperTerm 100000000 1535 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1536 : wheelUpsilonUpperTerm 100000000 1536 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1504 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1504 1 = 0 := wheelUpsilonUpperBlock_step b0 h1505
    have b2 : wheelUpsilonUpperBlock 100000000 1504 2 = 0 := wheelUpsilonUpperBlock_step b1 h1506
    have b3 : wheelUpsilonUpperBlock 100000000 1504 3 = 121764706 := wheelUpsilonUpperBlock_step b2 h1507
    have b4 : wheelUpsilonUpperBlock 100000000 1504 4 = 121764706 := wheelUpsilonUpperBlock_step b3 h1508
    have b5 : wheelUpsilonUpperBlock 100000000 1504 5 = 121764706 := wheelUpsilonUpperBlock_step b4 h1509
    have b6 : wheelUpsilonUpperBlock 100000000 1504 6 = 121764706 := wheelUpsilonUpperBlock_step b5 h1510
    have b7 : wheelUpsilonUpperBlock 100000000 1504 7 = 221897157 := wheelUpsilonUpperBlock_step b6 h1511
    have b8 : wheelUpsilonUpperBlock 100000000 1504 8 = 221897157 := wheelUpsilonUpperBlock_step b7 h1512
    have b9 : wheelUpsilonUpperBlock 100000000 1504 9 = 336953976 := wheelUpsilonUpperBlock_step b8 h1513
    have b10 : wheelUpsilonUpperBlock 100000000 1504 10 = 336953976 := wheelUpsilonUpperBlock_step b9 h1514
    have b11 : wheelUpsilonUpperBlock 100000000 1504 11 = 336953976 := wheelUpsilonUpperBlock_step b10 h1515
    have b12 : wheelUpsilonUpperBlock 100000000 1504 12 = 336953976 := wheelUpsilonUpperBlock_step b11 h1516
    have b13 : wheelUpsilonUpperBlock 100000000 1504 13 = 447787310 := wheelUpsilonUpperBlock_step b12 h1517
    have b14 : wheelUpsilonUpperBlock 100000000 1504 14 = 447787310 := wheelUpsilonUpperBlock_step b13 h1518
    have b15 : wheelUpsilonUpperBlock 100000000 1504 15 = 447787310 := wheelUpsilonUpperBlock_step b14 h1519
    have b16 : wheelUpsilonUpperBlock 100000000 1504 16 = 447787310 := wheelUpsilonUpperBlock_step b15 h1520
    have b17 : wheelUpsilonUpperBlock 100000000 1504 17 = 447787310 := wheelUpsilonUpperBlock_step b16 h1521
    have b18 : wheelUpsilonUpperBlock 100000000 1504 18 = 447787310 := wheelUpsilonUpperBlock_step b17 h1522
    have b19 : wheelUpsilonUpperBlock 100000000 1504 19 = 547918717 := wheelUpsilonUpperBlock_step b18 h1523
    have b20 : wheelUpsilonUpperBlock 100000000 1504 20 = 547918717 := wheelUpsilonUpperBlock_step b19 h1524
    have b21 : wheelUpsilonUpperBlock 100000000 1504 21 = 547918717 := wheelUpsilonUpperBlock_step b20 h1525
    have b22 : wheelUpsilonUpperBlock 100000000 1504 22 = 547918717 := wheelUpsilonUpperBlock_step b21 h1526
    have b23 : wheelUpsilonUpperBlock 100000000 1504 23 = 547918717 := wheelUpsilonUpperBlock_step b22 h1527
    have b24 : wheelUpsilonUpperBlock 100000000 1504 24 = 547918717 := wheelUpsilonUpperBlock_step b23 h1528
    have b25 : wheelUpsilonUpperBlock 100000000 1504 25 = 669657848 := wheelUpsilonUpperBlock_step b24 h1529
    have b26 : wheelUpsilonUpperBlock 100000000 1504 26 = 669657848 := wheelUpsilonUpperBlock_step b25 h1530
    have b27 : wheelUpsilonUpperBlock 100000000 1504 27 = 769788567 := wheelUpsilonUpperBlock_step b26 h1531
    have b28 : wheelUpsilonUpperBlock 100000000 1504 28 = 769788567 := wheelUpsilonUpperBlock_step b27 h1532
    have b29 : wheelUpsilonUpperBlock 100000000 1504 29 = 769788567 := wheelUpsilonUpperBlock_step b28 h1533
    have b30 : wheelUpsilonUpperBlock 100000000 1504 30 = 769788567 := wheelUpsilonUpperBlock_step b29 h1534
    have b31 : wheelUpsilonUpperBlock 100000000 1504 31 = 769788567 := wheelUpsilonUpperBlock_step b30 h1535
    have b32 : wheelUpsilonUpperBlock 100000000 1504 32 = 769788567 := wheelUpsilonUpperBlock_step b31 h1536
    exact b32
  ·
    have h1537 : wheelUpsilonUpperTerm 100000000 1537 = 111263737 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1538 : wheelUpsilonUpperTerm 100000000 1538 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1539 : wheelUpsilonUpperTerm 100000000 1539 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1540 : wheelUpsilonUpperTerm 100000000 1540 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1541 : wheelUpsilonUpperTerm 100000000 1541 = 112396695 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1542 : wheelUpsilonUpperTerm 100000000 1542 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1543 : wheelUpsilonUpperTerm 100000000 1543 = 100129702 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1543] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1544 : wheelUpsilonUpperTerm 100000000 1544 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1545 : wheelUpsilonUpperTerm 100000000 1545 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1546 : wheelUpsilonUpperTerm 100000000 1546 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1547 : wheelUpsilonUpperTerm 100000000 1547 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1548 : wheelUpsilonUpperTerm 100000000 1548 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1549 : wheelUpsilonUpperTerm 100000000 1549 = 100129199 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1549] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1550 : wheelUpsilonUpperTerm 100000000 1550 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1551 : wheelUpsilonUpperTerm 100000000 1551 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1552 : wheelUpsilonUpperTerm 100000000 1552 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1553 : wheelUpsilonUpperTerm 100000000 1553 = 100128866 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1553] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1554 : wheelUpsilonUpperTerm 100000000 1554 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1555 : wheelUpsilonUpperTerm 100000000 1555 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1556 : wheelUpsilonUpperTerm 100000000 1556 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1557 : wheelUpsilonUpperTerm 100000000 1557 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1558 : wheelUpsilonUpperTerm 100000000 1558 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1559 : wheelUpsilonUpperTerm 100000000 1559 = 100128370 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1559] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1560 : wheelUpsilonUpperTerm 100000000 1560 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1561 : wheelUpsilonUpperTerm 100000000 1561 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1562 : wheelUpsilonUpperTerm 100000000 1562 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1563 : wheelUpsilonUpperTerm 100000000 1563 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1564 : wheelUpsilonUpperTerm 100000000 1564 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1565 : wheelUpsilonUpperTerm 100000000 1565 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1566 : wheelUpsilonUpperTerm 100000000 1566 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1567 : wheelUpsilonUpperTerm 100000000 1567 = 100127714 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1567] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1568 : wheelUpsilonUpperTerm 100000000 1568 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1536 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1536 1 = 111263737 := wheelUpsilonUpperBlock_step b0 h1537
    have b2 : wheelUpsilonUpperBlock 100000000 1536 2 = 111263737 := wheelUpsilonUpperBlock_step b1 h1538
    have b3 : wheelUpsilonUpperBlock 100000000 1536 3 = 111263737 := wheelUpsilonUpperBlock_step b2 h1539
    have b4 : wheelUpsilonUpperBlock 100000000 1536 4 = 111263737 := wheelUpsilonUpperBlock_step b3 h1540
    have b5 : wheelUpsilonUpperBlock 100000000 1536 5 = 223660432 := wheelUpsilonUpperBlock_step b4 h1541
    have b6 : wheelUpsilonUpperBlock 100000000 1536 6 = 223660432 := wheelUpsilonUpperBlock_step b5 h1542
    have b7 : wheelUpsilonUpperBlock 100000000 1536 7 = 323790134 := wheelUpsilonUpperBlock_step b6 h1543
    have b8 : wheelUpsilonUpperBlock 100000000 1536 8 = 323790134 := wheelUpsilonUpperBlock_step b7 h1544
    have b9 : wheelUpsilonUpperBlock 100000000 1536 9 = 323790134 := wheelUpsilonUpperBlock_step b8 h1545
    have b10 : wheelUpsilonUpperBlock 100000000 1536 10 = 323790134 := wheelUpsilonUpperBlock_step b9 h1546
    have b11 : wheelUpsilonUpperBlock 100000000 1536 11 = 323790134 := wheelUpsilonUpperBlock_step b10 h1547
    have b12 : wheelUpsilonUpperBlock 100000000 1536 12 = 323790134 := wheelUpsilonUpperBlock_step b11 h1548
    have b13 : wheelUpsilonUpperBlock 100000000 1536 13 = 423919333 := wheelUpsilonUpperBlock_step b12 h1549
    have b14 : wheelUpsilonUpperBlock 100000000 1536 14 = 423919333 := wheelUpsilonUpperBlock_step b13 h1550
    have b15 : wheelUpsilonUpperBlock 100000000 1536 15 = 423919333 := wheelUpsilonUpperBlock_step b14 h1551
    have b16 : wheelUpsilonUpperBlock 100000000 1536 16 = 423919333 := wheelUpsilonUpperBlock_step b15 h1552
    have b17 : wheelUpsilonUpperBlock 100000000 1536 17 = 524048199 := wheelUpsilonUpperBlock_step b16 h1553
    have b18 : wheelUpsilonUpperBlock 100000000 1536 18 = 524048199 := wheelUpsilonUpperBlock_step b17 h1554
    have b19 : wheelUpsilonUpperBlock 100000000 1536 19 = 524048199 := wheelUpsilonUpperBlock_step b18 h1555
    have b20 : wheelUpsilonUpperBlock 100000000 1536 20 = 524048199 := wheelUpsilonUpperBlock_step b19 h1556
    have b21 : wheelUpsilonUpperBlock 100000000 1536 21 = 524048199 := wheelUpsilonUpperBlock_step b20 h1557
    have b22 : wheelUpsilonUpperBlock 100000000 1536 22 = 524048199 := wheelUpsilonUpperBlock_step b21 h1558
    have b23 : wheelUpsilonUpperBlock 100000000 1536 23 = 624176569 := wheelUpsilonUpperBlock_step b22 h1559
    have b24 : wheelUpsilonUpperBlock 100000000 1536 24 = 624176569 := wheelUpsilonUpperBlock_step b23 h1560
    have b25 : wheelUpsilonUpperBlock 100000000 1536 25 = 624176569 := wheelUpsilonUpperBlock_step b24 h1561
    have b26 : wheelUpsilonUpperBlock 100000000 1536 26 = 624176569 := wheelUpsilonUpperBlock_step b25 h1562
    have b27 : wheelUpsilonUpperBlock 100000000 1536 27 = 624176569 := wheelUpsilonUpperBlock_step b26 h1563
    have b28 : wheelUpsilonUpperBlock 100000000 1536 28 = 624176569 := wheelUpsilonUpperBlock_step b27 h1564
    have b29 : wheelUpsilonUpperBlock 100000000 1536 29 = 624176569 := wheelUpsilonUpperBlock_step b28 h1565
    have b30 : wheelUpsilonUpperBlock 100000000 1536 30 = 624176569 := wheelUpsilonUpperBlock_step b29 h1566
    have b31 : wheelUpsilonUpperBlock 100000000 1536 31 = 724304283 := wheelUpsilonUpperBlock_step b30 h1567
    have b32 : wheelUpsilonUpperBlock 100000000 1536 32 = 724304283 := wheelUpsilonUpperBlock_step b31 h1568
    exact b32
  ·
    have h1569 : wheelUpsilonUpperTerm 100000000 1569 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1570 : wheelUpsilonUpperTerm 100000000 1570 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1571 : wheelUpsilonUpperTerm 100000000 1571 = 100127389 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1572 : wheelUpsilonUpperTerm 100000000 1572 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1573 : wheelUpsilonUpperTerm 100000000 1573 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1574 : wheelUpsilonUpperTerm 100000000 1574 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1575 : wheelUpsilonUpperTerm 100000000 1575 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1576 : wheelUpsilonUpperTerm 100000000 1576 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1577 : wheelUpsilonUpperTerm 100000000 1577 = 113821139 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1578 : wheelUpsilonUpperTerm 100000000 1578 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1579 : wheelUpsilonUpperTerm 100000000 1579 = 100126743 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1579] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1580 : wheelUpsilonUpperTerm 100000000 1580 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1581 : wheelUpsilonUpperTerm 100000000 1581 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1582 : wheelUpsilonUpperTerm 100000000 1582 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1583 : wheelUpsilonUpperTerm 100000000 1583 = 100126423 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1583] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1584 : wheelUpsilonUpperTerm 100000000 1584 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1585 : wheelUpsilonUpperTerm 100000000 1585 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1586 : wheelUpsilonUpperTerm 100000000 1586 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1587 : wheelUpsilonUpperTerm 100000000 1587 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1588 : wheelUpsilonUpperTerm 100000000 1588 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1589 : wheelUpsilonUpperTerm 100000000 1589 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1590 : wheelUpsilonUpperTerm 100000000 1590 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1591 : wheelUpsilonUpperTerm 100000000 1591 = 110582011 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1592 : wheelUpsilonUpperTerm 100000000 1592 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1593 : wheelUpsilonUpperTerm 100000000 1593 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1594 : wheelUpsilonUpperTerm 100000000 1594 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1595 : wheelUpsilonUpperTerm 100000000 1595 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1596 : wheelUpsilonUpperTerm 100000000 1596 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1597 : wheelUpsilonUpperTerm 100000000 1597 = 100125314 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [1597] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1598 : wheelUpsilonUpperTerm 100000000 1598 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1599 : wheelUpsilonUpperTerm 100000000 1599 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h1600 : wheelUpsilonUpperTerm 100000000 1600 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 1568 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 1568 1 = 0 := wheelUpsilonUpperBlock_step b0 h1569
    have b2 : wheelUpsilonUpperBlock 100000000 1568 2 = 0 := wheelUpsilonUpperBlock_step b1 h1570
    have b3 : wheelUpsilonUpperBlock 100000000 1568 3 = 100127389 := wheelUpsilonUpperBlock_step b2 h1571
    have b4 : wheelUpsilonUpperBlock 100000000 1568 4 = 100127389 := wheelUpsilonUpperBlock_step b3 h1572
    have b5 : wheelUpsilonUpperBlock 100000000 1568 5 = 100127389 := wheelUpsilonUpperBlock_step b4 h1573
    have b6 : wheelUpsilonUpperBlock 100000000 1568 6 = 100127389 := wheelUpsilonUpperBlock_step b5 h1574
    have b7 : wheelUpsilonUpperBlock 100000000 1568 7 = 100127389 := wheelUpsilonUpperBlock_step b6 h1575
    have b8 : wheelUpsilonUpperBlock 100000000 1568 8 = 100127389 := wheelUpsilonUpperBlock_step b7 h1576
    have b9 : wheelUpsilonUpperBlock 100000000 1568 9 = 213948528 := wheelUpsilonUpperBlock_step b8 h1577
    have b10 : wheelUpsilonUpperBlock 100000000 1568 10 = 213948528 := wheelUpsilonUpperBlock_step b9 h1578
    have b11 : wheelUpsilonUpperBlock 100000000 1568 11 = 314075271 := wheelUpsilonUpperBlock_step b10 h1579
    have b12 : wheelUpsilonUpperBlock 100000000 1568 12 = 314075271 := wheelUpsilonUpperBlock_step b11 h1580
    have b13 : wheelUpsilonUpperBlock 100000000 1568 13 = 314075271 := wheelUpsilonUpperBlock_step b12 h1581
    have b14 : wheelUpsilonUpperBlock 100000000 1568 14 = 314075271 := wheelUpsilonUpperBlock_step b13 h1582
    have b15 : wheelUpsilonUpperBlock 100000000 1568 15 = 414201694 := wheelUpsilonUpperBlock_step b14 h1583
    have b16 : wheelUpsilonUpperBlock 100000000 1568 16 = 414201694 := wheelUpsilonUpperBlock_step b15 h1584
    have b17 : wheelUpsilonUpperBlock 100000000 1568 17 = 414201694 := wheelUpsilonUpperBlock_step b16 h1585
    have b18 : wheelUpsilonUpperBlock 100000000 1568 18 = 414201694 := wheelUpsilonUpperBlock_step b17 h1586
    have b19 : wheelUpsilonUpperBlock 100000000 1568 19 = 414201694 := wheelUpsilonUpperBlock_step b18 h1587
    have b20 : wheelUpsilonUpperBlock 100000000 1568 20 = 414201694 := wheelUpsilonUpperBlock_step b19 h1588
    have b21 : wheelUpsilonUpperBlock 100000000 1568 21 = 414201694 := wheelUpsilonUpperBlock_step b20 h1589
    have b22 : wheelUpsilonUpperBlock 100000000 1568 22 = 414201694 := wheelUpsilonUpperBlock_step b21 h1590
    have b23 : wheelUpsilonUpperBlock 100000000 1568 23 = 524783705 := wheelUpsilonUpperBlock_step b22 h1591
    have b24 : wheelUpsilonUpperBlock 100000000 1568 24 = 524783705 := wheelUpsilonUpperBlock_step b23 h1592
    have b25 : wheelUpsilonUpperBlock 100000000 1568 25 = 524783705 := wheelUpsilonUpperBlock_step b24 h1593
    have b26 : wheelUpsilonUpperBlock 100000000 1568 26 = 524783705 := wheelUpsilonUpperBlock_step b25 h1594
    have b27 : wheelUpsilonUpperBlock 100000000 1568 27 = 524783705 := wheelUpsilonUpperBlock_step b26 h1595
    have b28 : wheelUpsilonUpperBlock 100000000 1568 28 = 524783705 := wheelUpsilonUpperBlock_step b27 h1596
    have b29 : wheelUpsilonUpperBlock 100000000 1568 29 = 624909019 := wheelUpsilonUpperBlock_step b28 h1597
    have b30 : wheelUpsilonUpperBlock 100000000 1568 30 = 624909019 := wheelUpsilonUpperBlock_step b29 h1598
    have b31 : wheelUpsilonUpperBlock 100000000 1568 31 = 624909019 := wheelUpsilonUpperBlock_step b30 h1599
    have b32 : wheelUpsilonUpperBlock 100000000 1568 32 = 624909019 := wheelUpsilonUpperBlock_step b31 h1600
    exact b32

end Subcubic.Wheel210.UpsilonFinite
