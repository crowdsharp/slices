import Subcubic.SelbergPrefixPart08

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_10 :
    selbergScaledBlock 100000000 1376 32 = 1254442 ∧
    selbergScaledBlock 100000000 1408 17 = 502423 ∧
    selbergScaledBlock 100000000 1425 15 = 488295 ∧
    selbergScaledBlock 100000000 1440 32 = 1094431 ∧
    selbergScaledBlock 100000000 1472 32 = 1081701 ∧
    selbergScaledBlock 100000000 1504 32 = 1103416 ∧
    selbergScaledBlock 100000000 1536 32 = 1109522 ∧
    selbergScaledBlock 100000000 1568 32 = 933080 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1377 : selbergScaledTerm 100000000 1377 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1378 : selbergScaledTerm 100000000 1378 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1379 : selbergScaledTerm 100000000 1379 = 85034 := by
      rw [selbergScaledTerm_of_factors _ _ [7,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1380 : selbergScaledTerm 100000000 1380 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1381 : selbergScaledTerm 100000000 1381 = 72463 := by
      rw [selbergScaledTerm_of_factors _ _ [1381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1382 : selbergScaledTerm 100000000 1382 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1383 : selbergScaledTerm 100000000 1383 = 108695 := by
      rw [selbergScaledTerm_of_factors _ _ [3,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1384 : selbergScaledTerm 100000000 1384 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1385 : selbergScaledTerm 100000000 1385 = 90579 := by
      rw [selbergScaledTerm_of_factors _ _ [5,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1386 : selbergScaledTerm 100000000 1386 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1387 : selbergScaledTerm 100000000 1387 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [19,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1388 : selbergScaledTerm 100000000 1388 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1389 : selbergScaledTerm 100000000 1389 = 108225 := by
      rw [selbergScaledTerm_of_factors _ _ [3,463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1390 : selbergScaledTerm 100000000 1390 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1391 : selbergScaledTerm 100000000 1391 = 78616 := by
      rw [selbergScaledTerm_of_factors _ _ [13,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1392 : selbergScaledTerm 100000000 1392 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1393 : selbergScaledTerm 100000000 1393 = 84175 := by
      rw [selbergScaledTerm_of_factors _ _ [7,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1394 : selbergScaledTerm 100000000 1394 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1395 : selbergScaledTerm 100000000 1395 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1396 : selbergScaledTerm 100000000 1396 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1397 : selbergScaledTerm 100000000 1397 = 79365 := by
      rw [selbergScaledTerm_of_factors _ _ [11,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1398 : selbergScaledTerm 100000000 1398 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1399 : selbergScaledTerm 100000000 1399 = 71530 := by
      rw [selbergScaledTerm_of_factors _ _ [1399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1400 : selbergScaledTerm 100000000 1400 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1401 : selbergScaledTerm 100000000 1401 = 107296 := by
      rw [selbergScaledTerm_of_factors _ _ [3,467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1402 : selbergScaledTerm 100000000 1402 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1403 : selbergScaledTerm 100000000 1403 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [23,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1404 : selbergScaledTerm 100000000 1404 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1405 : selbergScaledTerm 100000000 1405 = 89285 := by
      rw [selbergScaledTerm_of_factors _ _ [5,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1406 : selbergScaledTerm 100000000 1406 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1407 : selbergScaledTerm 100000000 1407 = 126262 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1408 : selbergScaledTerm 100000000 1408 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1376 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1376 1 = 0 := selbergScaledBlock_step b0 h1377
    have b2 : selbergScaledBlock 100000000 1376 2 = 0 := selbergScaledBlock_step b1 h1378
    have b3 : selbergScaledBlock 100000000 1376 3 = 85034 := selbergScaledBlock_step b2 h1379
    have b4 : selbergScaledBlock 100000000 1376 4 = 85034 := selbergScaledBlock_step b3 h1380
    have b5 : selbergScaledBlock 100000000 1376 5 = 157497 := selbergScaledBlock_step b4 h1381
    have b6 : selbergScaledBlock 100000000 1376 6 = 157497 := selbergScaledBlock_step b5 h1382
    have b7 : selbergScaledBlock 100000000 1376 7 = 266192 := selbergScaledBlock_step b6 h1383
    have b8 : selbergScaledBlock 100000000 1376 8 = 266192 := selbergScaledBlock_step b7 h1384
    have b9 : selbergScaledBlock 100000000 1376 9 = 356771 := selbergScaledBlock_step b8 h1385
    have b10 : selbergScaledBlock 100000000 1376 10 = 356771 := selbergScaledBlock_step b9 h1386
    have b11 : selbergScaledBlock 100000000 1376 11 = 433931 := selbergScaledBlock_step b10 h1387
    have b12 : selbergScaledBlock 100000000 1376 12 = 433931 := selbergScaledBlock_step b11 h1388
    have b13 : selbergScaledBlock 100000000 1376 13 = 542156 := selbergScaledBlock_step b12 h1389
    have b14 : selbergScaledBlock 100000000 1376 14 = 542156 := selbergScaledBlock_step b13 h1390
    have b15 : selbergScaledBlock 100000000 1376 15 = 620772 := selbergScaledBlock_step b14 h1391
    have b16 : selbergScaledBlock 100000000 1376 16 = 620772 := selbergScaledBlock_step b15 h1392
    have b17 : selbergScaledBlock 100000000 1376 17 = 704947 := selbergScaledBlock_step b16 h1393
    have b18 : selbergScaledBlock 100000000 1376 18 = 704947 := selbergScaledBlock_step b17 h1394
    have b19 : selbergScaledBlock 100000000 1376 19 = 704947 := selbergScaledBlock_step b18 h1395
    have b20 : selbergScaledBlock 100000000 1376 20 = 704947 := selbergScaledBlock_step b19 h1396
    have b21 : selbergScaledBlock 100000000 1376 21 = 784312 := selbergScaledBlock_step b20 h1397
    have b22 : selbergScaledBlock 100000000 1376 22 = 784312 := selbergScaledBlock_step b21 h1398
    have b23 : selbergScaledBlock 100000000 1376 23 = 855842 := selbergScaledBlock_step b22 h1399
    have b24 : selbergScaledBlock 100000000 1376 24 = 855842 := selbergScaledBlock_step b23 h1400
    have b25 : selbergScaledBlock 100000000 1376 25 = 963138 := selbergScaledBlock_step b24 h1401
    have b26 : selbergScaledBlock 100000000 1376 26 = 963138 := selbergScaledBlock_step b25 h1402
    have b27 : selbergScaledBlock 100000000 1376 27 = 1038895 := selbergScaledBlock_step b26 h1403
    have b28 : selbergScaledBlock 100000000 1376 28 = 1038895 := selbergScaledBlock_step b27 h1404
    have b29 : selbergScaledBlock 100000000 1376 29 = 1128180 := selbergScaledBlock_step b28 h1405
    have b30 : selbergScaledBlock 100000000 1376 30 = 1128180 := selbergScaledBlock_step b29 h1406
    have b31 : selbergScaledBlock 100000000 1376 31 = 1254442 := selbergScaledBlock_step b30 h1407
    have b32 : selbergScaledBlock 100000000 1376 32 = 1254442 := selbergScaledBlock_step b31 h1408
    exact b32
  ·
    have h1409 : selbergScaledTerm 100000000 1409 = 71022 := by
      rw [selbergScaledTerm_of_factors _ _ [1409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1410 : selbergScaledTerm 100000000 1410 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1411 : selbergScaledTerm 100000000 1411 = 76219 := by
      rw [selbergScaledTerm_of_factors _ _ [17,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1412 : selbergScaledTerm 100000000 1412 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1413 : selbergScaledTerm 100000000 1413 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1414 : selbergScaledTerm 100000000 1414 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1415 : selbergScaledTerm 100000000 1415 = 88652 := by
      rw [selbergScaledTerm_of_factors _ _ [5,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1416 : selbergScaledTerm 100000000 1416 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1417 : selbergScaledTerm 100000000 1417 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [13,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1418 : selbergScaledTerm 100000000 1418 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1419 : selbergScaledTerm 100000000 1419 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1420 : selbergScaledTerm 100000000 1420 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1421 : selbergScaledTerm 100000000 1421 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1422 : selbergScaledTerm 100000000 1422 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1423 : selbergScaledTerm 100000000 1423 = 70323 := by
      rw [selbergScaledTerm_of_factors _ _ [1423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1424 : selbergScaledTerm 100000000 1424 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1425 : selbergScaledTerm 100000000 1425 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 1408 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1408 1 = 71022 := selbergScaledBlock_step b0 h1409
    have b2 : selbergScaledBlock 100000000 1408 2 = 71022 := selbergScaledBlock_step b1 h1410
    have b3 : selbergScaledBlock 100000000 1408 3 = 147241 := selbergScaledBlock_step b2 h1411
    have b4 : selbergScaledBlock 100000000 1408 4 = 147241 := selbergScaledBlock_step b3 h1412
    have b5 : selbergScaledBlock 100000000 1408 5 = 147241 := selbergScaledBlock_step b4 h1413
    have b6 : selbergScaledBlock 100000000 1408 6 = 147241 := selbergScaledBlock_step b5 h1414
    have b7 : selbergScaledBlock 100000000 1408 7 = 235893 := selbergScaledBlock_step b6 h1415
    have b8 : selbergScaledBlock 100000000 1408 8 = 235893 := selbergScaledBlock_step b7 h1416
    have b9 : selbergScaledBlock 100000000 1408 9 = 313053 := selbergScaledBlock_step b8 h1417
    have b10 : selbergScaledBlock 100000000 1408 10 = 313053 := selbergScaledBlock_step b9 h1418
    have b11 : selbergScaledBlock 100000000 1408 11 = 432100 := selbergScaledBlock_step b10 h1419
    have b12 : selbergScaledBlock 100000000 1408 12 = 432100 := selbergScaledBlock_step b11 h1420
    have b13 : selbergScaledBlock 100000000 1408 13 = 432100 := selbergScaledBlock_step b12 h1421
    have b14 : selbergScaledBlock 100000000 1408 14 = 432100 := selbergScaledBlock_step b13 h1422
    have b15 : selbergScaledBlock 100000000 1408 15 = 502423 := selbergScaledBlock_step b14 h1423
    have b16 : selbergScaledBlock 100000000 1408 16 = 502423 := selbergScaledBlock_step b15 h1424
    have b17 : selbergScaledBlock 100000000 1408 17 = 502423 := selbergScaledBlock_step b16 h1425
    exact b17
  ·
    have h1426 : selbergScaledTerm 100000000 1426 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1427 : selbergScaledTerm 100000000 1427 = 70126 := by
      rw [selbergScaledTerm_of_factors _ _ [1427] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1428 : selbergScaledTerm 100000000 1428 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1429 : selbergScaledTerm 100000000 1429 = 70028 := by
      rw [selbergScaledTerm_of_factors _ _ [1429] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1430 : selbergScaledTerm 100000000 1430 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1431 : selbergScaledTerm 100000000 1431 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1432 : selbergScaledTerm 100000000 1432 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1433 : selbergScaledTerm 100000000 1433 = 69832 := by
      rw [selbergScaledTerm_of_factors _ _ [1433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1434 : selbergScaledTerm 100000000 1434 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1435 : selbergScaledTerm 100000000 1435 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1436 : selbergScaledTerm 100000000 1436 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1437 : selbergScaledTerm 100000000 1437 = 104602 := by
      rw [selbergScaledTerm_of_factors _ _ [3,479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1438 : selbergScaledTerm 100000000 1438 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1439 : selbergScaledTerm 100000000 1439 = 69541 := by
      rw [selbergScaledTerm_of_factors _ _ [1439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1440 : selbergScaledTerm 100000000 1440 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1425 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1425 1 = 0 := selbergScaledBlock_step b0 h1426
    have b2 : selbergScaledBlock 100000000 1425 2 = 70126 := selbergScaledBlock_step b1 h1427
    have b3 : selbergScaledBlock 100000000 1425 3 = 70126 := selbergScaledBlock_step b2 h1428
    have b4 : selbergScaledBlock 100000000 1425 4 = 140154 := selbergScaledBlock_step b3 h1429
    have b5 : selbergScaledBlock 100000000 1425 5 = 140154 := selbergScaledBlock_step b4 h1430
    have b6 : selbergScaledBlock 100000000 1425 6 = 140154 := selbergScaledBlock_step b5 h1431
    have b7 : selbergScaledBlock 100000000 1425 7 = 140154 := selbergScaledBlock_step b6 h1432
    have b8 : selbergScaledBlock 100000000 1425 8 = 209986 := selbergScaledBlock_step b7 h1433
    have b9 : selbergScaledBlock 100000000 1425 9 = 209986 := selbergScaledBlock_step b8 h1434
    have b10 : selbergScaledBlock 100000000 1425 10 = 314152 := selbergScaledBlock_step b9 h1435
    have b11 : selbergScaledBlock 100000000 1425 11 = 314152 := selbergScaledBlock_step b10 h1436
    have b12 : selbergScaledBlock 100000000 1425 12 = 418754 := selbergScaledBlock_step b11 h1437
    have b13 : selbergScaledBlock 100000000 1425 13 = 418754 := selbergScaledBlock_step b12 h1438
    have b14 : selbergScaledBlock 100000000 1425 14 = 488295 := selbergScaledBlock_step b13 h1439
    have b15 : selbergScaledBlock 100000000 1425 15 = 488295 := selbergScaledBlock_step b14 h1440
    exact b15
  ·
    have h1441 : selbergScaledTerm 100000000 1441 = 76923 := by
      rw [selbergScaledTerm_of_factors _ _ [11,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1442 : selbergScaledTerm 100000000 1442 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1443 : selbergScaledTerm 100000000 1443 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1444 : selbergScaledTerm 100000000 1444 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1445 : selbergScaledTerm 100000000 1445 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1446 : selbergScaledTerm 100000000 1446 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1447 : selbergScaledTerm 100000000 1447 = 69156 := by
      rw [selbergScaledTerm_of_factors _ _ [1447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1448 : selbergScaledTerm 100000000 1448 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1449 : selbergScaledTerm 100000000 1449 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1450 : selbergScaledTerm 100000000 1450 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1451 : selbergScaledTerm 100000000 1451 = 68965 := by
      rw [selbergScaledTerm_of_factors _ _ [1451] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1452 : selbergScaledTerm 100000000 1452 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1453 : selbergScaledTerm 100000000 1453 = 68870 := by
      rw [selbergScaledTerm_of_factors _ _ [1453] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1454 : selbergScaledTerm 100000000 1454 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1455 : selbergScaledTerm 100000000 1455 = 130208 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1456 : selbergScaledTerm 100000000 1456 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1457 : selbergScaledTerm 100000000 1457 = 72463 := by
      rw [selbergScaledTerm_of_factors _ _ [31,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1458 : selbergScaledTerm 100000000 1458 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1459 : selbergScaledTerm 100000000 1459 = 68587 := by
      rw [selbergScaledTerm_of_factors _ _ [1459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1460 : selbergScaledTerm 100000000 1460 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1461 : selbergScaledTerm 100000000 1461 = 102880 := by
      rw [selbergScaledTerm_of_factors _ _ [3,487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1462 : selbergScaledTerm 100000000 1462 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1463 : selbergScaledTerm 100000000 1463 = 92592 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1464 : selbergScaledTerm 100000000 1464 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1465 : selbergScaledTerm 100000000 1465 = 85616 := by
      rw [selbergScaledTerm_of_factors _ _ [5,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1466 : selbergScaledTerm 100000000 1466 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1467 : selbergScaledTerm 100000000 1467 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1468 : selbergScaledTerm 100000000 1468 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1469 : selbergScaledTerm 100000000 1469 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [13,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1470 : selbergScaledTerm 100000000 1470 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1471 : selbergScaledTerm 100000000 1471 = 68027 := by
      rw [selbergScaledTerm_of_factors _ _ [1471] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1472 : selbergScaledTerm 100000000 1472 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1440 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1440 1 = 76923 := selbergScaledBlock_step b0 h1441
    have b2 : selbergScaledBlock 100000000 1440 2 = 76923 := selbergScaledBlock_step b1 h1442
    have b3 : selbergScaledBlock 100000000 1440 3 = 192663 := selbergScaledBlock_step b2 h1443
    have b4 : selbergScaledBlock 100000000 1440 4 = 192663 := selbergScaledBlock_step b3 h1444
    have b5 : selbergScaledBlock 100000000 1440 5 = 192663 := selbergScaledBlock_step b4 h1445
    have b6 : selbergScaledBlock 100000000 1440 6 = 192663 := selbergScaledBlock_step b5 h1446
    have b7 : selbergScaledBlock 100000000 1440 7 = 261819 := selbergScaledBlock_step b6 h1447
    have b8 : selbergScaledBlock 100000000 1440 8 = 261819 := selbergScaledBlock_step b7 h1448
    have b9 : selbergScaledBlock 100000000 1440 9 = 261819 := selbergScaledBlock_step b8 h1449
    have b10 : selbergScaledBlock 100000000 1440 10 = 261819 := selbergScaledBlock_step b9 h1450
    have b11 : selbergScaledBlock 100000000 1440 11 = 330784 := selbergScaledBlock_step b10 h1451
    have b12 : selbergScaledBlock 100000000 1440 12 = 330784 := selbergScaledBlock_step b11 h1452
    have b13 : selbergScaledBlock 100000000 1440 13 = 399654 := selbergScaledBlock_step b12 h1453
    have b14 : selbergScaledBlock 100000000 1440 14 = 399654 := selbergScaledBlock_step b13 h1454
    have b15 : selbergScaledBlock 100000000 1440 15 = 529862 := selbergScaledBlock_step b14 h1455
    have b16 : selbergScaledBlock 100000000 1440 16 = 529862 := selbergScaledBlock_step b15 h1456
    have b17 : selbergScaledBlock 100000000 1440 17 = 602325 := selbergScaledBlock_step b16 h1457
    have b18 : selbergScaledBlock 100000000 1440 18 = 602325 := selbergScaledBlock_step b17 h1458
    have b19 : selbergScaledBlock 100000000 1440 19 = 670912 := selbergScaledBlock_step b18 h1459
    have b20 : selbergScaledBlock 100000000 1440 20 = 670912 := selbergScaledBlock_step b19 h1460
    have b21 : selbergScaledBlock 100000000 1440 21 = 773792 := selbergScaledBlock_step b20 h1461
    have b22 : selbergScaledBlock 100000000 1440 22 = 773792 := selbergScaledBlock_step b21 h1462
    have b23 : selbergScaledBlock 100000000 1440 23 = 866384 := selbergScaledBlock_step b22 h1463
    have b24 : selbergScaledBlock 100000000 1440 24 = 866384 := selbergScaledBlock_step b23 h1464
    have b25 : selbergScaledBlock 100000000 1440 25 = 952000 := selbergScaledBlock_step b24 h1465
    have b26 : selbergScaledBlock 100000000 1440 26 = 952000 := selbergScaledBlock_step b25 h1466
    have b27 : selbergScaledBlock 100000000 1440 27 = 952000 := selbergScaledBlock_step b26 h1467
    have b28 : selbergScaledBlock 100000000 1440 28 = 952000 := selbergScaledBlock_step b27 h1468
    have b29 : selbergScaledBlock 100000000 1440 29 = 1026404 := selbergScaledBlock_step b28 h1469
    have b30 : selbergScaledBlock 100000000 1440 30 = 1026404 := selbergScaledBlock_step b29 h1470
    have b31 : selbergScaledBlock 100000000 1440 31 = 1094431 := selbergScaledBlock_step b30 h1471
    have b32 : selbergScaledBlock 100000000 1440 32 = 1094431 := selbergScaledBlock_step b31 h1472
    exact b32
  ·
    have h1473 : selbergScaledTerm 100000000 1473 = 102040 := by
      rw [selbergScaledTerm_of_factors _ _ [3,491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1474 : selbergScaledTerm 100000000 1474 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1475 : selbergScaledTerm 100000000 1475 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1476 : selbergScaledTerm 100000000 1476 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1477 : selbergScaledTerm 100000000 1477 = 79365 := by
      rw [selbergScaledTerm_of_factors _ _ [7,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1478 : selbergScaledTerm 100000000 1478 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1479 : selbergScaledTerm 100000000 1479 = 111607 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1480 : selbergScaledTerm 100000000 1480 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1481 : selbergScaledTerm 100000000 1481 = 67567 := by
      rw [selbergScaledTerm_of_factors _ _ [1481] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1482 : selbergScaledTerm 100000000 1482 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1483 : selbergScaledTerm 100000000 1483 = 67476 := by
      rw [selbergScaledTerm_of_factors _ _ [1483] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1484 : selbergScaledTerm 100000000 1484 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1485 : selbergScaledTerm 100000000 1485 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1486 : selbergScaledTerm 100000000 1486 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1487 : selbergScaledTerm 100000000 1487 = 67294 := by
      rw [selbergScaledTerm_of_factors _ _ [1487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1488 : selbergScaledTerm 100000000 1488 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1489 : selbergScaledTerm 100000000 1489 = 67204 := by
      rw [selbergScaledTerm_of_factors _ _ [1489] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1490 : selbergScaledTerm 100000000 1490 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1491 : selbergScaledTerm 100000000 1491 = 119047 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1492 : selbergScaledTerm 100000000 1492 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1493 : selbergScaledTerm 100000000 1493 = 67024 := by
      rw [selbergScaledTerm_of_factors _ _ [1493] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1494 : selbergScaledTerm 100000000 1494 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1495 : selbergScaledTerm 100000000 1495 = 94696 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1496 : selbergScaledTerm 100000000 1496 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1497 : selbergScaledTerm 100000000 1497 = 100401 := by
      rw [selbergScaledTerm_of_factors _ _ [3,499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1498 : selbergScaledTerm 100000000 1498 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1499 : selbergScaledTerm 100000000 1499 = 66755 := by
      rw [selbergScaledTerm_of_factors _ _ [1499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1500 : selbergScaledTerm 100000000 1500 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1501 : selbergScaledTerm 100000000 1501 = 71225 := by
      rw [selbergScaledTerm_of_factors _ _ [19,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1502 : selbergScaledTerm 100000000 1502 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1503 : selbergScaledTerm 100000000 1503 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1504 : selbergScaledTerm 100000000 1504 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1472 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1472 1 = 102040 := selbergScaledBlock_step b0 h1473
    have b2 : selbergScaledBlock 100000000 1472 2 = 102040 := selbergScaledBlock_step b1 h1474
    have b3 : selbergScaledBlock 100000000 1472 3 = 102040 := selbergScaledBlock_step b2 h1475
    have b4 : selbergScaledBlock 100000000 1472 4 = 102040 := selbergScaledBlock_step b3 h1476
    have b5 : selbergScaledBlock 100000000 1472 5 = 181405 := selbergScaledBlock_step b4 h1477
    have b6 : selbergScaledBlock 100000000 1472 6 = 181405 := selbergScaledBlock_step b5 h1478
    have b7 : selbergScaledBlock 100000000 1472 7 = 293012 := selbergScaledBlock_step b6 h1479
    have b8 : selbergScaledBlock 100000000 1472 8 = 293012 := selbergScaledBlock_step b7 h1480
    have b9 : selbergScaledBlock 100000000 1472 9 = 360579 := selbergScaledBlock_step b8 h1481
    have b10 : selbergScaledBlock 100000000 1472 10 = 360579 := selbergScaledBlock_step b9 h1482
    have b11 : selbergScaledBlock 100000000 1472 11 = 428055 := selbergScaledBlock_step b10 h1483
    have b12 : selbergScaledBlock 100000000 1472 12 = 428055 := selbergScaledBlock_step b11 h1484
    have b13 : selbergScaledBlock 100000000 1472 13 = 428055 := selbergScaledBlock_step b12 h1485
    have b14 : selbergScaledBlock 100000000 1472 14 = 428055 := selbergScaledBlock_step b13 h1486
    have b15 : selbergScaledBlock 100000000 1472 15 = 495349 := selbergScaledBlock_step b14 h1487
    have b16 : selbergScaledBlock 100000000 1472 16 = 495349 := selbergScaledBlock_step b15 h1488
    have b17 : selbergScaledBlock 100000000 1472 17 = 562553 := selbergScaledBlock_step b16 h1489
    have b18 : selbergScaledBlock 100000000 1472 18 = 562553 := selbergScaledBlock_step b17 h1490
    have b19 : selbergScaledBlock 100000000 1472 19 = 681600 := selbergScaledBlock_step b18 h1491
    have b20 : selbergScaledBlock 100000000 1472 20 = 681600 := selbergScaledBlock_step b19 h1492
    have b21 : selbergScaledBlock 100000000 1472 21 = 748624 := selbergScaledBlock_step b20 h1493
    have b22 : selbergScaledBlock 100000000 1472 22 = 748624 := selbergScaledBlock_step b21 h1494
    have b23 : selbergScaledBlock 100000000 1472 23 = 843320 := selbergScaledBlock_step b22 h1495
    have b24 : selbergScaledBlock 100000000 1472 24 = 843320 := selbergScaledBlock_step b23 h1496
    have b25 : selbergScaledBlock 100000000 1472 25 = 943721 := selbergScaledBlock_step b24 h1497
    have b26 : selbergScaledBlock 100000000 1472 26 = 943721 := selbergScaledBlock_step b25 h1498
    have b27 : selbergScaledBlock 100000000 1472 27 = 1010476 := selbergScaledBlock_step b26 h1499
    have b28 : selbergScaledBlock 100000000 1472 28 = 1010476 := selbergScaledBlock_step b27 h1500
    have b29 : selbergScaledBlock 100000000 1472 29 = 1081701 := selbergScaledBlock_step b28 h1501
    have b30 : selbergScaledBlock 100000000 1472 30 = 1081701 := selbergScaledBlock_step b29 h1502
    have b31 : selbergScaledBlock 100000000 1472 31 = 1081701 := selbergScaledBlock_step b30 h1503
    have b32 : selbergScaledBlock 100000000 1472 32 = 1081701 := selbergScaledBlock_step b31 h1504
    exact b32
  ·
    have h1505 : selbergScaledTerm 100000000 1505 = 99206 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1506 : selbergScaledTerm 100000000 1506 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1507 : selbergScaledTerm 100000000 1507 = 73529 := by
      rw [selbergScaledTerm_of_factors _ _ [11,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1508 : selbergScaledTerm 100000000 1508 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1509 : selbergScaledTerm 100000000 1509 = 99601 := by
      rw [selbergScaledTerm_of_factors _ _ [3,503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1510 : selbergScaledTerm 100000000 1510 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1511 : selbergScaledTerm 100000000 1511 = 66225 := by
      rw [selbergScaledTerm_of_factors _ _ [1511] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1512 : selbergScaledTerm 100000000 1512 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1513 : selbergScaledTerm 100000000 1513 = 71022 := by
      rw [selbergScaledTerm_of_factors _ _ [17,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1514 : selbergScaledTerm 100000000 1514 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1515 : selbergScaledTerm 100000000 1515 = 125000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1516 : selbergScaledTerm 100000000 1516 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1517 : selbergScaledTerm 100000000 1517 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [37,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1518 : selbergScaledTerm 100000000 1518 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1519 : selbergScaledTerm 100000000 1519 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1520 : selbergScaledTerm 100000000 1520 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1521 : selbergScaledTerm 100000000 1521 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1522 : selbergScaledTerm 100000000 1522 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1523 : selbergScaledTerm 100000000 1523 = 65703 := by
      rw [selbergScaledTerm_of_factors _ _ [1523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1524 : selbergScaledTerm 100000000 1524 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1525 : selbergScaledTerm 100000000 1525 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1526 : selbergScaledTerm 100000000 1526 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1527 : selbergScaledTerm 100000000 1527 = 98425 := by
      rw [selbergScaledTerm_of_factors _ _ [3,509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1528 : selbergScaledTerm 100000000 1528 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1529 : selbergScaledTerm 100000000 1529 = 72463 := by
      rw [selbergScaledTerm_of_factors _ _ [11,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1530 : selbergScaledTerm 100000000 1530 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1531 : selbergScaledTerm 100000000 1531 = 65359 := by
      rw [selbergScaledTerm_of_factors _ _ [1531] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1532 : selbergScaledTerm 100000000 1532 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1533 : selbergScaledTerm 100000000 1533 = 115740 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1534 : selbergScaledTerm 100000000 1534 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1535 : selbergScaledTerm 100000000 1535 = 81699 := by
      rw [selbergScaledTerm_of_factors _ _ [5,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1536 : selbergScaledTerm 100000000 1536 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1504 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1504 1 = 99206 := selbergScaledBlock_step b0 h1505
    have b2 : selbergScaledBlock 100000000 1504 2 = 99206 := selbergScaledBlock_step b1 h1506
    have b3 : selbergScaledBlock 100000000 1504 3 = 172735 := selbergScaledBlock_step b2 h1507
    have b4 : selbergScaledBlock 100000000 1504 4 = 172735 := selbergScaledBlock_step b3 h1508
    have b5 : selbergScaledBlock 100000000 1504 5 = 272336 := selbergScaledBlock_step b4 h1509
    have b6 : selbergScaledBlock 100000000 1504 6 = 272336 := selbergScaledBlock_step b5 h1510
    have b7 : selbergScaledBlock 100000000 1504 7 = 338561 := selbergScaledBlock_step b6 h1511
    have b8 : selbergScaledBlock 100000000 1504 8 = 338561 := selbergScaledBlock_step b7 h1512
    have b9 : selbergScaledBlock 100000000 1504 9 = 409583 := selbergScaledBlock_step b8 h1513
    have b10 : selbergScaledBlock 100000000 1504 10 = 409583 := selbergScaledBlock_step b9 h1514
    have b11 : selbergScaledBlock 100000000 1504 11 = 534583 := selbergScaledBlock_step b10 h1515
    have b12 : selbergScaledBlock 100000000 1504 12 = 534583 := selbergScaledBlock_step b11 h1516
    have b13 : selbergScaledBlock 100000000 1504 13 = 604027 := selbergScaledBlock_step b12 h1517
    have b14 : selbergScaledBlock 100000000 1504 14 = 604027 := selbergScaledBlock_step b13 h1518
    have b15 : selbergScaledBlock 100000000 1504 15 = 604027 := selbergScaledBlock_step b14 h1519
    have b16 : selbergScaledBlock 100000000 1504 16 = 604027 := selbergScaledBlock_step b15 h1520
    have b17 : selbergScaledBlock 100000000 1504 17 = 604027 := selbergScaledBlock_step b16 h1521
    have b18 : selbergScaledBlock 100000000 1504 18 = 604027 := selbergScaledBlock_step b17 h1522
    have b19 : selbergScaledBlock 100000000 1504 19 = 669730 := selbergScaledBlock_step b18 h1523
    have b20 : selbergScaledBlock 100000000 1504 20 = 669730 := selbergScaledBlock_step b19 h1524
    have b21 : selbergScaledBlock 100000000 1504 21 = 669730 := selbergScaledBlock_step b20 h1525
    have b22 : selbergScaledBlock 100000000 1504 22 = 669730 := selbergScaledBlock_step b21 h1526
    have b23 : selbergScaledBlock 100000000 1504 23 = 768155 := selbergScaledBlock_step b22 h1527
    have b24 : selbergScaledBlock 100000000 1504 24 = 768155 := selbergScaledBlock_step b23 h1528
    have b25 : selbergScaledBlock 100000000 1504 25 = 840618 := selbergScaledBlock_step b24 h1529
    have b26 : selbergScaledBlock 100000000 1504 26 = 840618 := selbergScaledBlock_step b25 h1530
    have b27 : selbergScaledBlock 100000000 1504 27 = 905977 := selbergScaledBlock_step b26 h1531
    have b28 : selbergScaledBlock 100000000 1504 28 = 905977 := selbergScaledBlock_step b27 h1532
    have b29 : selbergScaledBlock 100000000 1504 29 = 1021717 := selbergScaledBlock_step b28 h1533
    have b30 : selbergScaledBlock 100000000 1504 30 = 1021717 := selbergScaledBlock_step b29 h1534
    have b31 : selbergScaledBlock 100000000 1504 31 = 1103416 := selbergScaledBlock_step b30 h1535
    have b32 : selbergScaledBlock 100000000 1504 32 = 1103416 := selbergScaledBlock_step b31 h1536
    exact b32
  ·
    have h1537 : selbergScaledTerm 100000000 1537 = 68681 := by
      rw [selbergScaledTerm_of_factors _ _ [29,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1538 : selbergScaledTerm 100000000 1538 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1539 : selbergScaledTerm 100000000 1539 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1540 : selbergScaledTerm 100000000 1540 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1541 : selbergScaledTerm 100000000 1541 = 68870 := by
      rw [selbergScaledTerm_of_factors _ _ [23,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1542 : selbergScaledTerm 100000000 1542 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1543 : selbergScaledTerm 100000000 1543 = 64850 := by
      rw [selbergScaledTerm_of_factors _ _ [1543] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1544 : selbergScaledTerm 100000000 1544 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1545 : selbergScaledTerm 100000000 1545 = 122549 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1546 : selbergScaledTerm 100000000 1546 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1547 : selbergScaledTerm 100000000 1547 = 86805 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1548 : selbergScaledTerm 100000000 1548 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1549 : selbergScaledTerm 100000000 1549 = 64599 := by
      rw [selbergScaledTerm_of_factors _ _ [1549] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1550 : selbergScaledTerm 100000000 1550 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1551 : selbergScaledTerm 100000000 1551 = 108695 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1552 : selbergScaledTerm 100000000 1552 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1553 : selbergScaledTerm 100000000 1553 = 64432 := by
      rw [selbergScaledTerm_of_factors _ _ [1553] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1554 : selbergScaledTerm 100000000 1554 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1555 : selbergScaledTerm 100000000 1555 = 80645 := by
      rw [selbergScaledTerm_of_factors _ _ [5,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1556 : selbergScaledTerm 100000000 1556 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1557 : selbergScaledTerm 100000000 1557 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1558 : selbergScaledTerm 100000000 1558 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1559 : selbergScaledTerm 100000000 1559 = 64184 := by
      rw [selbergScaledTerm_of_factors _ _ [1559] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1560 : selbergScaledTerm 100000000 1560 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1561 : selbergScaledTerm 100000000 1561 = 75075 := by
      rw [selbergScaledTerm_of_factors _ _ [7,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1562 : selbergScaledTerm 100000000 1562 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1563 : selbergScaledTerm 100000000 1563 = 96153 := by
      rw [selbergScaledTerm_of_factors _ _ [3,521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1564 : selbergScaledTerm 100000000 1564 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1565 : selbergScaledTerm 100000000 1565 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [5,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1566 : selbergScaledTerm 100000000 1566 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1567 : selbergScaledTerm 100000000 1567 = 63856 := by
      rw [selbergScaledTerm_of_factors _ _ [1567] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1568 : selbergScaledTerm 100000000 1568 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1536 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1536 1 = 68681 := selbergScaledBlock_step b0 h1537
    have b2 : selbergScaledBlock 100000000 1536 2 = 68681 := selbergScaledBlock_step b1 h1538
    have b3 : selbergScaledBlock 100000000 1536 3 = 68681 := selbergScaledBlock_step b2 h1539
    have b4 : selbergScaledBlock 100000000 1536 4 = 68681 := selbergScaledBlock_step b3 h1540
    have b5 : selbergScaledBlock 100000000 1536 5 = 137551 := selbergScaledBlock_step b4 h1541
    have b6 : selbergScaledBlock 100000000 1536 6 = 137551 := selbergScaledBlock_step b5 h1542
    have b7 : selbergScaledBlock 100000000 1536 7 = 202401 := selbergScaledBlock_step b6 h1543
    have b8 : selbergScaledBlock 100000000 1536 8 = 202401 := selbergScaledBlock_step b7 h1544
    have b9 : selbergScaledBlock 100000000 1536 9 = 324950 := selbergScaledBlock_step b8 h1545
    have b10 : selbergScaledBlock 100000000 1536 10 = 324950 := selbergScaledBlock_step b9 h1546
    have b11 : selbergScaledBlock 100000000 1536 11 = 411755 := selbergScaledBlock_step b10 h1547
    have b12 : selbergScaledBlock 100000000 1536 12 = 411755 := selbergScaledBlock_step b11 h1548
    have b13 : selbergScaledBlock 100000000 1536 13 = 476354 := selbergScaledBlock_step b12 h1549
    have b14 : selbergScaledBlock 100000000 1536 14 = 476354 := selbergScaledBlock_step b13 h1550
    have b15 : selbergScaledBlock 100000000 1536 15 = 585049 := selbergScaledBlock_step b14 h1551
    have b16 : selbergScaledBlock 100000000 1536 16 = 585049 := selbergScaledBlock_step b15 h1552
    have b17 : selbergScaledBlock 100000000 1536 17 = 649481 := selbergScaledBlock_step b16 h1553
    have b18 : selbergScaledBlock 100000000 1536 18 = 649481 := selbergScaledBlock_step b17 h1554
    have b19 : selbergScaledBlock 100000000 1536 19 = 730126 := selbergScaledBlock_step b18 h1555
    have b20 : selbergScaledBlock 100000000 1536 20 = 730126 := selbergScaledBlock_step b19 h1556
    have b21 : selbergScaledBlock 100000000 1536 21 = 730126 := selbergScaledBlock_step b20 h1557
    have b22 : selbergScaledBlock 100000000 1536 22 = 730126 := selbergScaledBlock_step b21 h1558
    have b23 : selbergScaledBlock 100000000 1536 23 = 794310 := selbergScaledBlock_step b22 h1559
    have b24 : selbergScaledBlock 100000000 1536 24 = 794310 := selbergScaledBlock_step b23 h1560
    have b25 : selbergScaledBlock 100000000 1536 25 = 869385 := selbergScaledBlock_step b24 h1561
    have b26 : selbergScaledBlock 100000000 1536 26 = 869385 := selbergScaledBlock_step b25 h1562
    have b27 : selbergScaledBlock 100000000 1536 27 = 965538 := selbergScaledBlock_step b26 h1563
    have b28 : selbergScaledBlock 100000000 1536 28 = 965538 := selbergScaledBlock_step b27 h1564
    have b29 : selbergScaledBlock 100000000 1536 29 = 1045666 := selbergScaledBlock_step b28 h1565
    have b30 : selbergScaledBlock 100000000 1536 30 = 1045666 := selbergScaledBlock_step b29 h1566
    have b31 : selbergScaledBlock 100000000 1536 31 = 1109522 := selbergScaledBlock_step b30 h1567
    have b32 : selbergScaledBlock 100000000 1536 32 = 1109522 := selbergScaledBlock_step b31 h1568
    exact b32
  ·
    have h1569 : selbergScaledTerm 100000000 1569 = 95785 := by
      rw [selbergScaledTerm_of_factors _ _ [3,523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1570 : selbergScaledTerm 100000000 1570 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1571 : selbergScaledTerm 100000000 1571 = 63694 := by
      rw [selbergScaledTerm_of_factors _ _ [1571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1572 : selbergScaledTerm 100000000 1572 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1573 : selbergScaledTerm 100000000 1573 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1574 : selbergScaledTerm 100000000 1574 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1575 : selbergScaledTerm 100000000 1575 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1576 : selbergScaledTerm 100000000 1576 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1577 : selbergScaledTerm 100000000 1577 = 67750 := by
      rw [selbergScaledTerm_of_factors _ _ [19,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1578 : selbergScaledTerm 100000000 1578 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1579 : selbergScaledTerm 100000000 1579 = 63371 := by
      rw [selbergScaledTerm_of_factors _ _ [1579] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1580 : selbergScaledTerm 100000000 1580 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1581 : selbergScaledTerm 100000000 1581 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1582 : selbergScaledTerm 100000000 1582 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1583 : selbergScaledTerm 100000000 1583 = 63211 := by
      rw [selbergScaledTerm_of_factors _ _ [1583] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1584 : selbergScaledTerm 100000000 1584 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1585 : selbergScaledTerm 100000000 1585 = 79113 := by
      rw [selbergScaledTerm_of_factors _ _ [5,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1586 : selbergScaledTerm 100000000 1586 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1587 : selbergScaledTerm 100000000 1587 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1588 : selbergScaledTerm 100000000 1588 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1589 : selbergScaledTerm 100000000 1589 = 73746 := by
      rw [selbergScaledTerm_of_factors _ _ [7,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1590 : selbergScaledTerm 100000000 1590 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1591 : selbergScaledTerm 100000000 1591 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [37,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1592 : selbergScaledTerm 100000000 1592 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1593 : selbergScaledTerm 100000000 1593 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1594 : selbergScaledTerm 100000000 1594 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1595 : selbergScaledTerm 100000000 1595 = 89285 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1596 : selbergScaledTerm 100000000 1596 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1597 : selbergScaledTerm 100000000 1597 = 62656 := by
      rw [selbergScaledTerm_of_factors _ _ [1597] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1598 : selbergScaledTerm 100000000 1598 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1599 : selbergScaledTerm 100000000 1599 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1600 : selbergScaledTerm 100000000 1600 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 1568 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 1568 1 = 95785 := selbergScaledBlock_step b0 h1569
    have b2 : selbergScaledBlock 100000000 1568 2 = 95785 := selbergScaledBlock_step b1 h1570
    have b3 : selbergScaledBlock 100000000 1568 3 = 159479 := selbergScaledBlock_step b2 h1571
    have b4 : selbergScaledBlock 100000000 1568 4 = 159479 := selbergScaledBlock_step b3 h1572
    have b5 : selbergScaledBlock 100000000 1568 5 = 159479 := selbergScaledBlock_step b4 h1573
    have b6 : selbergScaledBlock 100000000 1568 6 = 159479 := selbergScaledBlock_step b5 h1574
    have b7 : selbergScaledBlock 100000000 1568 7 = 159479 := selbergScaledBlock_step b6 h1575
    have b8 : selbergScaledBlock 100000000 1568 8 = 159479 := selbergScaledBlock_step b7 h1576
    have b9 : selbergScaledBlock 100000000 1568 9 = 227229 := selbergScaledBlock_step b8 h1577
    have b10 : selbergScaledBlock 100000000 1568 10 = 227229 := selbergScaledBlock_step b9 h1578
    have b11 : selbergScaledBlock 100000000 1568 11 = 290600 := selbergScaledBlock_step b10 h1579
    have b12 : selbergScaledBlock 100000000 1568 12 = 290600 := selbergScaledBlock_step b11 h1580
    have b13 : selbergScaledBlock 100000000 1568 13 = 394766 := selbergScaledBlock_step b12 h1581
    have b14 : selbergScaledBlock 100000000 1568 14 = 394766 := selbergScaledBlock_step b13 h1582
    have b15 : selbergScaledBlock 100000000 1568 15 = 457977 := selbergScaledBlock_step b14 h1583
    have b16 : selbergScaledBlock 100000000 1568 16 = 457977 := selbergScaledBlock_step b15 h1584
    have b17 : selbergScaledBlock 100000000 1568 17 = 537090 := selbergScaledBlock_step b16 h1585
    have b18 : selbergScaledBlock 100000000 1568 18 = 537090 := selbergScaledBlock_step b17 h1586
    have b19 : selbergScaledBlock 100000000 1568 19 = 537090 := selbergScaledBlock_step b18 h1587
    have b20 : selbergScaledBlock 100000000 1568 20 = 537090 := selbergScaledBlock_step b19 h1588
    have b21 : selbergScaledBlock 100000000 1568 21 = 610836 := selbergScaledBlock_step b20 h1589
    have b22 : selbergScaledBlock 100000000 1568 22 = 610836 := selbergScaledBlock_step b21 h1590
    have b23 : selbergScaledBlock 100000000 1568 23 = 676973 := selbergScaledBlock_step b22 h1591
    have b24 : selbergScaledBlock 100000000 1568 24 = 676973 := selbergScaledBlock_step b23 h1592
    have b25 : selbergScaledBlock 100000000 1568 25 = 676973 := selbergScaledBlock_step b24 h1593
    have b26 : selbergScaledBlock 100000000 1568 26 = 676973 := selbergScaledBlock_step b25 h1594
    have b27 : selbergScaledBlock 100000000 1568 27 = 766258 := selbergScaledBlock_step b26 h1595
    have b28 : selbergScaledBlock 100000000 1568 28 = 766258 := selbergScaledBlock_step b27 h1596
    have b29 : selbergScaledBlock 100000000 1568 29 = 828914 := selbergScaledBlock_step b28 h1597
    have b30 : selbergScaledBlock 100000000 1568 30 = 828914 := selbergScaledBlock_step b29 h1598
    have b31 : selbergScaledBlock 100000000 1568 31 = 933080 := selbergScaledBlock_step b30 h1599
    have b32 : selbergScaledBlock 100000000 1568 32 = 933080 := selbergScaledBlock_step b31 h1600
    exact b32

end Subcubic.SelbergFinite
