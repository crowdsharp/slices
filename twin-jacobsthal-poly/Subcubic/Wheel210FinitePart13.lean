import Subcubic.Wheel210FinitePart12

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_13 :
    wheelScaledBlock 100000000 1408 64 = 1141646 ∧
    wheelScaledBlock 100000000 1472 62 = 958290 ∧
    wheelScaledBlock 100000000 1534 2 = 0 ∧
    wheelScaledBlock 100000000 1536 64 = 846291 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1409 : wheelScaledTerm 100000000 1409 = 71022 := by
      rw [wheelScaledTerm_of_factors _ _ [1409] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1410 : wheelScaledTerm 100000000 1410 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1411 : wheelScaledTerm 100000000 1411 = 76219 := by
      rw [wheelScaledTerm_of_factors _ _ [17,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1412 : wheelScaledTerm 100000000 1412 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1413 : wheelScaledTerm 100000000 1413 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1414 : wheelScaledTerm 100000000 1414 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1415 : wheelScaledTerm 100000000 1415 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1416 : wheelScaledTerm 100000000 1416 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1417 : wheelScaledTerm 100000000 1417 = 77160 := by
      rw [wheelScaledTerm_of_factors _ _ [13,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1418 : wheelScaledTerm 100000000 1418 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1419 : wheelScaledTerm 100000000 1419 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1420 : wheelScaledTerm 100000000 1420 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1421 : wheelScaledTerm 100000000 1421 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1422 : wheelScaledTerm 100000000 1422 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1423 : wheelScaledTerm 100000000 1423 = 70323 := by
      rw [wheelScaledTerm_of_factors _ _ [1423] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1424 : wheelScaledTerm 100000000 1424 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1425 : wheelScaledTerm 100000000 1425 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1426 : wheelScaledTerm 100000000 1426 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1427 : wheelScaledTerm 100000000 1427 = 70126 := by
      rw [wheelScaledTerm_of_factors _ _ [1427] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1428 : wheelScaledTerm 100000000 1428 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1429 : wheelScaledTerm 100000000 1429 = 70028 := by
      rw [wheelScaledTerm_of_factors _ _ [1429] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1430 : wheelScaledTerm 100000000 1430 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1431 : wheelScaledTerm 100000000 1431 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1432 : wheelScaledTerm 100000000 1432 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1433 : wheelScaledTerm 100000000 1433 = 69832 := by
      rw [wheelScaledTerm_of_factors _ _ [1433] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1434 : wheelScaledTerm 100000000 1434 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1435 : wheelScaledTerm 100000000 1435 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1436 : wheelScaledTerm 100000000 1436 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1437 : wheelScaledTerm 100000000 1437 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1438 : wheelScaledTerm 100000000 1438 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1439 : wheelScaledTerm 100000000 1439 = 69541 := by
      rw [wheelScaledTerm_of_factors _ _ [1439] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1440 : wheelScaledTerm 100000000 1440 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1441 : wheelScaledTerm 100000000 1441 = 76923 := by
      rw [wheelScaledTerm_of_factors _ _ [11,131] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1442 : wheelScaledTerm 100000000 1442 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1443 : wheelScaledTerm 100000000 1443 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1444 : wheelScaledTerm 100000000 1444 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1445 : wheelScaledTerm 100000000 1445 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1446 : wheelScaledTerm 100000000 1446 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1447 : wheelScaledTerm 100000000 1447 = 69156 := by
      rw [wheelScaledTerm_of_factors _ _ [1447] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1448 : wheelScaledTerm 100000000 1448 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1449 : wheelScaledTerm 100000000 1449 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1450 : wheelScaledTerm 100000000 1450 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1451 : wheelScaledTerm 100000000 1451 = 68965 := by
      rw [wheelScaledTerm_of_factors _ _ [1451] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1452 : wheelScaledTerm 100000000 1452 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1453 : wheelScaledTerm 100000000 1453 = 68870 := by
      rw [wheelScaledTerm_of_factors _ _ [1453] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1454 : wheelScaledTerm 100000000 1454 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1455 : wheelScaledTerm 100000000 1455 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1456 : wheelScaledTerm 100000000 1456 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1457 : wheelScaledTerm 100000000 1457 = 72463 := by
      rw [wheelScaledTerm_of_factors _ _ [31,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1458 : wheelScaledTerm 100000000 1458 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1459 : wheelScaledTerm 100000000 1459 = 68587 := by
      rw [wheelScaledTerm_of_factors _ _ [1459] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1460 : wheelScaledTerm 100000000 1460 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1461 : wheelScaledTerm 100000000 1461 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1462 : wheelScaledTerm 100000000 1462 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1463 : wheelScaledTerm 100000000 1463 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1464 : wheelScaledTerm 100000000 1464 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1465 : wheelScaledTerm 100000000 1465 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1466 : wheelScaledTerm 100000000 1466 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1467 : wheelScaledTerm 100000000 1467 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1468 : wheelScaledTerm 100000000 1468 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1469 : wheelScaledTerm 100000000 1469 = 74404 := by
      rw [wheelScaledTerm_of_factors _ _ [13,113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1470 : wheelScaledTerm 100000000 1470 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1471 : wheelScaledTerm 100000000 1471 = 68027 := by
      rw [wheelScaledTerm_of_factors _ _ [1471] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1472 : wheelScaledTerm 100000000 1472 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1408 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1408 1 = 71022 := wheelScaledBlock_step b0 h1409
    have b2 : wheelScaledBlock 100000000 1408 2 = 71022 := wheelScaledBlock_step b1 h1410
    have b3 : wheelScaledBlock 100000000 1408 3 = 147241 := wheelScaledBlock_step b2 h1411
    have b4 : wheelScaledBlock 100000000 1408 4 = 147241 := wheelScaledBlock_step b3 h1412
    have b5 : wheelScaledBlock 100000000 1408 5 = 147241 := wheelScaledBlock_step b4 h1413
    have b6 : wheelScaledBlock 100000000 1408 6 = 147241 := wheelScaledBlock_step b5 h1414
    have b7 : wheelScaledBlock 100000000 1408 7 = 147241 := wheelScaledBlock_step b6 h1415
    have b8 : wheelScaledBlock 100000000 1408 8 = 147241 := wheelScaledBlock_step b7 h1416
    have b9 : wheelScaledBlock 100000000 1408 9 = 224401 := wheelScaledBlock_step b8 h1417
    have b10 : wheelScaledBlock 100000000 1408 10 = 224401 := wheelScaledBlock_step b9 h1418
    have b11 : wheelScaledBlock 100000000 1408 11 = 224401 := wheelScaledBlock_step b10 h1419
    have b12 : wheelScaledBlock 100000000 1408 12 = 224401 := wheelScaledBlock_step b11 h1420
    have b13 : wheelScaledBlock 100000000 1408 13 = 224401 := wheelScaledBlock_step b12 h1421
    have b14 : wheelScaledBlock 100000000 1408 14 = 224401 := wheelScaledBlock_step b13 h1422
    have b15 : wheelScaledBlock 100000000 1408 15 = 294724 := wheelScaledBlock_step b14 h1423
    have b16 : wheelScaledBlock 100000000 1408 16 = 294724 := wheelScaledBlock_step b15 h1424
    have b17 : wheelScaledBlock 100000000 1408 17 = 294724 := wheelScaledBlock_step b16 h1425
    have b18 : wheelScaledBlock 100000000 1408 18 = 294724 := wheelScaledBlock_step b17 h1426
    have b19 : wheelScaledBlock 100000000 1408 19 = 364850 := wheelScaledBlock_step b18 h1427
    have b20 : wheelScaledBlock 100000000 1408 20 = 364850 := wheelScaledBlock_step b19 h1428
    have b21 : wheelScaledBlock 100000000 1408 21 = 434878 := wheelScaledBlock_step b20 h1429
    have b22 : wheelScaledBlock 100000000 1408 22 = 434878 := wheelScaledBlock_step b21 h1430
    have b23 : wheelScaledBlock 100000000 1408 23 = 434878 := wheelScaledBlock_step b22 h1431
    have b24 : wheelScaledBlock 100000000 1408 24 = 434878 := wheelScaledBlock_step b23 h1432
    have b25 : wheelScaledBlock 100000000 1408 25 = 504710 := wheelScaledBlock_step b24 h1433
    have b26 : wheelScaledBlock 100000000 1408 26 = 504710 := wheelScaledBlock_step b25 h1434
    have b27 : wheelScaledBlock 100000000 1408 27 = 504710 := wheelScaledBlock_step b26 h1435
    have b28 : wheelScaledBlock 100000000 1408 28 = 504710 := wheelScaledBlock_step b27 h1436
    have b29 : wheelScaledBlock 100000000 1408 29 = 504710 := wheelScaledBlock_step b28 h1437
    have b30 : wheelScaledBlock 100000000 1408 30 = 504710 := wheelScaledBlock_step b29 h1438
    have b31 : wheelScaledBlock 100000000 1408 31 = 574251 := wheelScaledBlock_step b30 h1439
    have b32 : wheelScaledBlock 100000000 1408 32 = 574251 := wheelScaledBlock_step b31 h1440
    have b33 : wheelScaledBlock 100000000 1408 33 = 651174 := wheelScaledBlock_step b32 h1441
    have b34 : wheelScaledBlock 100000000 1408 34 = 651174 := wheelScaledBlock_step b33 h1442
    have b35 : wheelScaledBlock 100000000 1408 35 = 651174 := wheelScaledBlock_step b34 h1443
    have b36 : wheelScaledBlock 100000000 1408 36 = 651174 := wheelScaledBlock_step b35 h1444
    have b37 : wheelScaledBlock 100000000 1408 37 = 651174 := wheelScaledBlock_step b36 h1445
    have b38 : wheelScaledBlock 100000000 1408 38 = 651174 := wheelScaledBlock_step b37 h1446
    have b39 : wheelScaledBlock 100000000 1408 39 = 720330 := wheelScaledBlock_step b38 h1447
    have b40 : wheelScaledBlock 100000000 1408 40 = 720330 := wheelScaledBlock_step b39 h1448
    have b41 : wheelScaledBlock 100000000 1408 41 = 720330 := wheelScaledBlock_step b40 h1449
    have b42 : wheelScaledBlock 100000000 1408 42 = 720330 := wheelScaledBlock_step b41 h1450
    have b43 : wheelScaledBlock 100000000 1408 43 = 789295 := wheelScaledBlock_step b42 h1451
    have b44 : wheelScaledBlock 100000000 1408 44 = 789295 := wheelScaledBlock_step b43 h1452
    have b45 : wheelScaledBlock 100000000 1408 45 = 858165 := wheelScaledBlock_step b44 h1453
    have b46 : wheelScaledBlock 100000000 1408 46 = 858165 := wheelScaledBlock_step b45 h1454
    have b47 : wheelScaledBlock 100000000 1408 47 = 858165 := wheelScaledBlock_step b46 h1455
    have b48 : wheelScaledBlock 100000000 1408 48 = 858165 := wheelScaledBlock_step b47 h1456
    have b49 : wheelScaledBlock 100000000 1408 49 = 930628 := wheelScaledBlock_step b48 h1457
    have b50 : wheelScaledBlock 100000000 1408 50 = 930628 := wheelScaledBlock_step b49 h1458
    have b51 : wheelScaledBlock 100000000 1408 51 = 999215 := wheelScaledBlock_step b50 h1459
    have b52 : wheelScaledBlock 100000000 1408 52 = 999215 := wheelScaledBlock_step b51 h1460
    have b53 : wheelScaledBlock 100000000 1408 53 = 999215 := wheelScaledBlock_step b52 h1461
    have b54 : wheelScaledBlock 100000000 1408 54 = 999215 := wheelScaledBlock_step b53 h1462
    have b55 : wheelScaledBlock 100000000 1408 55 = 999215 := wheelScaledBlock_step b54 h1463
    have b56 : wheelScaledBlock 100000000 1408 56 = 999215 := wheelScaledBlock_step b55 h1464
    have b57 : wheelScaledBlock 100000000 1408 57 = 999215 := wheelScaledBlock_step b56 h1465
    have b58 : wheelScaledBlock 100000000 1408 58 = 999215 := wheelScaledBlock_step b57 h1466
    have b59 : wheelScaledBlock 100000000 1408 59 = 999215 := wheelScaledBlock_step b58 h1467
    have b60 : wheelScaledBlock 100000000 1408 60 = 999215 := wheelScaledBlock_step b59 h1468
    have b61 : wheelScaledBlock 100000000 1408 61 = 1073619 := wheelScaledBlock_step b60 h1469
    have b62 : wheelScaledBlock 100000000 1408 62 = 1073619 := wheelScaledBlock_step b61 h1470
    have b63 : wheelScaledBlock 100000000 1408 63 = 1141646 := wheelScaledBlock_step b62 h1471
    have b64 : wheelScaledBlock 100000000 1408 64 = 1141646 := wheelScaledBlock_step b63 h1472
    exact b64
  ·
    have h1473 : wheelScaledTerm 100000000 1473 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1474 : wheelScaledTerm 100000000 1474 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1475 : wheelScaledTerm 100000000 1475 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1476 : wheelScaledTerm 100000000 1476 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1477 : wheelScaledTerm 100000000 1477 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1478 : wheelScaledTerm 100000000 1478 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1479 : wheelScaledTerm 100000000 1479 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1480 : wheelScaledTerm 100000000 1480 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1481 : wheelScaledTerm 100000000 1481 = 67567 := by
      rw [wheelScaledTerm_of_factors _ _ [1481] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1482 : wheelScaledTerm 100000000 1482 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1483 : wheelScaledTerm 100000000 1483 = 67476 := by
      rw [wheelScaledTerm_of_factors _ _ [1483] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1484 : wheelScaledTerm 100000000 1484 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1485 : wheelScaledTerm 100000000 1485 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1486 : wheelScaledTerm 100000000 1486 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1487 : wheelScaledTerm 100000000 1487 = 67294 := by
      rw [wheelScaledTerm_of_factors _ _ [1487] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1488 : wheelScaledTerm 100000000 1488 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1489 : wheelScaledTerm 100000000 1489 = 67204 := by
      rw [wheelScaledTerm_of_factors _ _ [1489] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1490 : wheelScaledTerm 100000000 1490 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1491 : wheelScaledTerm 100000000 1491 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1492 : wheelScaledTerm 100000000 1492 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1493 : wheelScaledTerm 100000000 1493 = 67024 := by
      rw [wheelScaledTerm_of_factors _ _ [1493] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1494 : wheelScaledTerm 100000000 1494 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1495 : wheelScaledTerm 100000000 1495 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1496 : wheelScaledTerm 100000000 1496 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1497 : wheelScaledTerm 100000000 1497 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1498 : wheelScaledTerm 100000000 1498 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1499 : wheelScaledTerm 100000000 1499 = 66755 := by
      rw [wheelScaledTerm_of_factors _ _ [1499] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1500 : wheelScaledTerm 100000000 1500 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1501 : wheelScaledTerm 100000000 1501 = 71225 := by
      rw [wheelScaledTerm_of_factors _ _ [19,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1502 : wheelScaledTerm 100000000 1502 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1503 : wheelScaledTerm 100000000 1503 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1504 : wheelScaledTerm 100000000 1504 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1505 : wheelScaledTerm 100000000 1505 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1506 : wheelScaledTerm 100000000 1506 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1507 : wheelScaledTerm 100000000 1507 = 73529 := by
      rw [wheelScaledTerm_of_factors _ _ [11,137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1508 : wheelScaledTerm 100000000 1508 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1509 : wheelScaledTerm 100000000 1509 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1510 : wheelScaledTerm 100000000 1510 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1511 : wheelScaledTerm 100000000 1511 = 66225 := by
      rw [wheelScaledTerm_of_factors _ _ [1511] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1512 : wheelScaledTerm 100000000 1512 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1513 : wheelScaledTerm 100000000 1513 = 71022 := by
      rw [wheelScaledTerm_of_factors _ _ [17,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1514 : wheelScaledTerm 100000000 1514 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1515 : wheelScaledTerm 100000000 1515 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1516 : wheelScaledTerm 100000000 1516 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1517 : wheelScaledTerm 100000000 1517 = 69444 := by
      rw [wheelScaledTerm_of_factors _ _ [37,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1518 : wheelScaledTerm 100000000 1518 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1519 : wheelScaledTerm 100000000 1519 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1520 : wheelScaledTerm 100000000 1520 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1521 : wheelScaledTerm 100000000 1521 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1522 : wheelScaledTerm 100000000 1522 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1523 : wheelScaledTerm 100000000 1523 = 65703 := by
      rw [wheelScaledTerm_of_factors _ _ [1523] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1524 : wheelScaledTerm 100000000 1524 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1525 : wheelScaledTerm 100000000 1525 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1526 : wheelScaledTerm 100000000 1526 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1527 : wheelScaledTerm 100000000 1527 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1528 : wheelScaledTerm 100000000 1528 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1529 : wheelScaledTerm 100000000 1529 = 72463 := by
      rw [wheelScaledTerm_of_factors _ _ [11,139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1530 : wheelScaledTerm 100000000 1530 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1531 : wheelScaledTerm 100000000 1531 = 65359 := by
      rw [wheelScaledTerm_of_factors _ _ [1531] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1532 : wheelScaledTerm 100000000 1532 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1533 : wheelScaledTerm 100000000 1533 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1534 : wheelScaledTerm 100000000 1534 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1472 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1472 1 = 0 := wheelScaledBlock_step b0 h1473
    have b2 : wheelScaledBlock 100000000 1472 2 = 0 := wheelScaledBlock_step b1 h1474
    have b3 : wheelScaledBlock 100000000 1472 3 = 0 := wheelScaledBlock_step b2 h1475
    have b4 : wheelScaledBlock 100000000 1472 4 = 0 := wheelScaledBlock_step b3 h1476
    have b5 : wheelScaledBlock 100000000 1472 5 = 0 := wheelScaledBlock_step b4 h1477
    have b6 : wheelScaledBlock 100000000 1472 6 = 0 := wheelScaledBlock_step b5 h1478
    have b7 : wheelScaledBlock 100000000 1472 7 = 0 := wheelScaledBlock_step b6 h1479
    have b8 : wheelScaledBlock 100000000 1472 8 = 0 := wheelScaledBlock_step b7 h1480
    have b9 : wheelScaledBlock 100000000 1472 9 = 67567 := wheelScaledBlock_step b8 h1481
    have b10 : wheelScaledBlock 100000000 1472 10 = 67567 := wheelScaledBlock_step b9 h1482
    have b11 : wheelScaledBlock 100000000 1472 11 = 135043 := wheelScaledBlock_step b10 h1483
    have b12 : wheelScaledBlock 100000000 1472 12 = 135043 := wheelScaledBlock_step b11 h1484
    have b13 : wheelScaledBlock 100000000 1472 13 = 135043 := wheelScaledBlock_step b12 h1485
    have b14 : wheelScaledBlock 100000000 1472 14 = 135043 := wheelScaledBlock_step b13 h1486
    have b15 : wheelScaledBlock 100000000 1472 15 = 202337 := wheelScaledBlock_step b14 h1487
    have b16 : wheelScaledBlock 100000000 1472 16 = 202337 := wheelScaledBlock_step b15 h1488
    have b17 : wheelScaledBlock 100000000 1472 17 = 269541 := wheelScaledBlock_step b16 h1489
    have b18 : wheelScaledBlock 100000000 1472 18 = 269541 := wheelScaledBlock_step b17 h1490
    have b19 : wheelScaledBlock 100000000 1472 19 = 269541 := wheelScaledBlock_step b18 h1491
    have b20 : wheelScaledBlock 100000000 1472 20 = 269541 := wheelScaledBlock_step b19 h1492
    have b21 : wheelScaledBlock 100000000 1472 21 = 336565 := wheelScaledBlock_step b20 h1493
    have b22 : wheelScaledBlock 100000000 1472 22 = 336565 := wheelScaledBlock_step b21 h1494
    have b23 : wheelScaledBlock 100000000 1472 23 = 336565 := wheelScaledBlock_step b22 h1495
    have b24 : wheelScaledBlock 100000000 1472 24 = 336565 := wheelScaledBlock_step b23 h1496
    have b25 : wheelScaledBlock 100000000 1472 25 = 336565 := wheelScaledBlock_step b24 h1497
    have b26 : wheelScaledBlock 100000000 1472 26 = 336565 := wheelScaledBlock_step b25 h1498
    have b27 : wheelScaledBlock 100000000 1472 27 = 403320 := wheelScaledBlock_step b26 h1499
    have b28 : wheelScaledBlock 100000000 1472 28 = 403320 := wheelScaledBlock_step b27 h1500
    have b29 : wheelScaledBlock 100000000 1472 29 = 474545 := wheelScaledBlock_step b28 h1501
    have b30 : wheelScaledBlock 100000000 1472 30 = 474545 := wheelScaledBlock_step b29 h1502
    have b31 : wheelScaledBlock 100000000 1472 31 = 474545 := wheelScaledBlock_step b30 h1503
    have b32 : wheelScaledBlock 100000000 1472 32 = 474545 := wheelScaledBlock_step b31 h1504
    have b33 : wheelScaledBlock 100000000 1472 33 = 474545 := wheelScaledBlock_step b32 h1505
    have b34 : wheelScaledBlock 100000000 1472 34 = 474545 := wheelScaledBlock_step b33 h1506
    have b35 : wheelScaledBlock 100000000 1472 35 = 548074 := wheelScaledBlock_step b34 h1507
    have b36 : wheelScaledBlock 100000000 1472 36 = 548074 := wheelScaledBlock_step b35 h1508
    have b37 : wheelScaledBlock 100000000 1472 37 = 548074 := wheelScaledBlock_step b36 h1509
    have b38 : wheelScaledBlock 100000000 1472 38 = 548074 := wheelScaledBlock_step b37 h1510
    have b39 : wheelScaledBlock 100000000 1472 39 = 614299 := wheelScaledBlock_step b38 h1511
    have b40 : wheelScaledBlock 100000000 1472 40 = 614299 := wheelScaledBlock_step b39 h1512
    have b41 : wheelScaledBlock 100000000 1472 41 = 685321 := wheelScaledBlock_step b40 h1513
    have b42 : wheelScaledBlock 100000000 1472 42 = 685321 := wheelScaledBlock_step b41 h1514
    have b43 : wheelScaledBlock 100000000 1472 43 = 685321 := wheelScaledBlock_step b42 h1515
    have b44 : wheelScaledBlock 100000000 1472 44 = 685321 := wheelScaledBlock_step b43 h1516
    have b45 : wheelScaledBlock 100000000 1472 45 = 754765 := wheelScaledBlock_step b44 h1517
    have b46 : wheelScaledBlock 100000000 1472 46 = 754765 := wheelScaledBlock_step b45 h1518
    have b47 : wheelScaledBlock 100000000 1472 47 = 754765 := wheelScaledBlock_step b46 h1519
    have b48 : wheelScaledBlock 100000000 1472 48 = 754765 := wheelScaledBlock_step b47 h1520
    have b49 : wheelScaledBlock 100000000 1472 49 = 754765 := wheelScaledBlock_step b48 h1521
    have b50 : wheelScaledBlock 100000000 1472 50 = 754765 := wheelScaledBlock_step b49 h1522
    have b51 : wheelScaledBlock 100000000 1472 51 = 820468 := wheelScaledBlock_step b50 h1523
    have b52 : wheelScaledBlock 100000000 1472 52 = 820468 := wheelScaledBlock_step b51 h1524
    have b53 : wheelScaledBlock 100000000 1472 53 = 820468 := wheelScaledBlock_step b52 h1525
    have b54 : wheelScaledBlock 100000000 1472 54 = 820468 := wheelScaledBlock_step b53 h1526
    have b55 : wheelScaledBlock 100000000 1472 55 = 820468 := wheelScaledBlock_step b54 h1527
    have b56 : wheelScaledBlock 100000000 1472 56 = 820468 := wheelScaledBlock_step b55 h1528
    have b57 : wheelScaledBlock 100000000 1472 57 = 892931 := wheelScaledBlock_step b56 h1529
    have b58 : wheelScaledBlock 100000000 1472 58 = 892931 := wheelScaledBlock_step b57 h1530
    have b59 : wheelScaledBlock 100000000 1472 59 = 958290 := wheelScaledBlock_step b58 h1531
    have b60 : wheelScaledBlock 100000000 1472 60 = 958290 := wheelScaledBlock_step b59 h1532
    have b61 : wheelScaledBlock 100000000 1472 61 = 958290 := wheelScaledBlock_step b60 h1533
    have b62 : wheelScaledBlock 100000000 1472 62 = 958290 := wheelScaledBlock_step b61 h1534
    exact b62
  ·
    have h1535 : wheelScaledTerm 100000000 1535 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1536 : wheelScaledTerm 100000000 1536 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1534 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1534 1 = 0 := wheelScaledBlock_step b0 h1535
    have b2 : wheelScaledBlock 100000000 1534 2 = 0 := wheelScaledBlock_step b1 h1536
    exact b2
  ·
    have h1537 : wheelScaledTerm 100000000 1537 = 68681 := by
      rw [wheelScaledTerm_of_factors _ _ [29,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1538 : wheelScaledTerm 100000000 1538 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1539 : wheelScaledTerm 100000000 1539 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1540 : wheelScaledTerm 100000000 1540 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1541 : wheelScaledTerm 100000000 1541 = 68870 := by
      rw [wheelScaledTerm_of_factors _ _ [23,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1542 : wheelScaledTerm 100000000 1542 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1543 : wheelScaledTerm 100000000 1543 = 64850 := by
      rw [wheelScaledTerm_of_factors _ _ [1543] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1544 : wheelScaledTerm 100000000 1544 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1545 : wheelScaledTerm 100000000 1545 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1546 : wheelScaledTerm 100000000 1546 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1547 : wheelScaledTerm 100000000 1547 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1548 : wheelScaledTerm 100000000 1548 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1549 : wheelScaledTerm 100000000 1549 = 64599 := by
      rw [wheelScaledTerm_of_factors _ _ [1549] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1550 : wheelScaledTerm 100000000 1550 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1551 : wheelScaledTerm 100000000 1551 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1552 : wheelScaledTerm 100000000 1552 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1553 : wheelScaledTerm 100000000 1553 = 64432 := by
      rw [wheelScaledTerm_of_factors _ _ [1553] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1554 : wheelScaledTerm 100000000 1554 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1555 : wheelScaledTerm 100000000 1555 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1556 : wheelScaledTerm 100000000 1556 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1557 : wheelScaledTerm 100000000 1557 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1558 : wheelScaledTerm 100000000 1558 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1559 : wheelScaledTerm 100000000 1559 = 64184 := by
      rw [wheelScaledTerm_of_factors _ _ [1559] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1560 : wheelScaledTerm 100000000 1560 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1561 : wheelScaledTerm 100000000 1561 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1562 : wheelScaledTerm 100000000 1562 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1563 : wheelScaledTerm 100000000 1563 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1564 : wheelScaledTerm 100000000 1564 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1565 : wheelScaledTerm 100000000 1565 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1566 : wheelScaledTerm 100000000 1566 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1567 : wheelScaledTerm 100000000 1567 = 63856 := by
      rw [wheelScaledTerm_of_factors _ _ [1567] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1568 : wheelScaledTerm 100000000 1568 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1569 : wheelScaledTerm 100000000 1569 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1570 : wheelScaledTerm 100000000 1570 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1571 : wheelScaledTerm 100000000 1571 = 63694 := by
      rw [wheelScaledTerm_of_factors _ _ [1571] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1572 : wheelScaledTerm 100000000 1572 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1573 : wheelScaledTerm 100000000 1573 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,11,13] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1574 : wheelScaledTerm 100000000 1574 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1575 : wheelScaledTerm 100000000 1575 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1576 : wheelScaledTerm 100000000 1576 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1577 : wheelScaledTerm 100000000 1577 = 67750 := by
      rw [wheelScaledTerm_of_factors _ _ [19,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1578 : wheelScaledTerm 100000000 1578 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1579 : wheelScaledTerm 100000000 1579 = 63371 := by
      rw [wheelScaledTerm_of_factors _ _ [1579] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1580 : wheelScaledTerm 100000000 1580 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1581 : wheelScaledTerm 100000000 1581 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1582 : wheelScaledTerm 100000000 1582 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1583 : wheelScaledTerm 100000000 1583 = 63211 := by
      rw [wheelScaledTerm_of_factors _ _ [1583] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1584 : wheelScaledTerm 100000000 1584 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1585 : wheelScaledTerm 100000000 1585 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1586 : wheelScaledTerm 100000000 1586 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1587 : wheelScaledTerm 100000000 1587 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1588 : wheelScaledTerm 100000000 1588 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1589 : wheelScaledTerm 100000000 1589 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1590 : wheelScaledTerm 100000000 1590 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1591 : wheelScaledTerm 100000000 1591 = 66137 := by
      rw [wheelScaledTerm_of_factors _ _ [37,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1592 : wheelScaledTerm 100000000 1592 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1593 : wheelScaledTerm 100000000 1593 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1594 : wheelScaledTerm 100000000 1594 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1595 : wheelScaledTerm 100000000 1595 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1596 : wheelScaledTerm 100000000 1596 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1597 : wheelScaledTerm 100000000 1597 = 62656 := by
      rw [wheelScaledTerm_of_factors _ _ [1597] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1598 : wheelScaledTerm 100000000 1598 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1599 : wheelScaledTerm 100000000 1599 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1600 : wheelScaledTerm 100000000 1600 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1536 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1536 1 = 68681 := wheelScaledBlock_step b0 h1537
    have b2 : wheelScaledBlock 100000000 1536 2 = 68681 := wheelScaledBlock_step b1 h1538
    have b3 : wheelScaledBlock 100000000 1536 3 = 68681 := wheelScaledBlock_step b2 h1539
    have b4 : wheelScaledBlock 100000000 1536 4 = 68681 := wheelScaledBlock_step b3 h1540
    have b5 : wheelScaledBlock 100000000 1536 5 = 137551 := wheelScaledBlock_step b4 h1541
    have b6 : wheelScaledBlock 100000000 1536 6 = 137551 := wheelScaledBlock_step b5 h1542
    have b7 : wheelScaledBlock 100000000 1536 7 = 202401 := wheelScaledBlock_step b6 h1543
    have b8 : wheelScaledBlock 100000000 1536 8 = 202401 := wheelScaledBlock_step b7 h1544
    have b9 : wheelScaledBlock 100000000 1536 9 = 202401 := wheelScaledBlock_step b8 h1545
    have b10 : wheelScaledBlock 100000000 1536 10 = 202401 := wheelScaledBlock_step b9 h1546
    have b11 : wheelScaledBlock 100000000 1536 11 = 202401 := wheelScaledBlock_step b10 h1547
    have b12 : wheelScaledBlock 100000000 1536 12 = 202401 := wheelScaledBlock_step b11 h1548
    have b13 : wheelScaledBlock 100000000 1536 13 = 267000 := wheelScaledBlock_step b12 h1549
    have b14 : wheelScaledBlock 100000000 1536 14 = 267000 := wheelScaledBlock_step b13 h1550
    have b15 : wheelScaledBlock 100000000 1536 15 = 267000 := wheelScaledBlock_step b14 h1551
    have b16 : wheelScaledBlock 100000000 1536 16 = 267000 := wheelScaledBlock_step b15 h1552
    have b17 : wheelScaledBlock 100000000 1536 17 = 331432 := wheelScaledBlock_step b16 h1553
    have b18 : wheelScaledBlock 100000000 1536 18 = 331432 := wheelScaledBlock_step b17 h1554
    have b19 : wheelScaledBlock 100000000 1536 19 = 331432 := wheelScaledBlock_step b18 h1555
    have b20 : wheelScaledBlock 100000000 1536 20 = 331432 := wheelScaledBlock_step b19 h1556
    have b21 : wheelScaledBlock 100000000 1536 21 = 331432 := wheelScaledBlock_step b20 h1557
    have b22 : wheelScaledBlock 100000000 1536 22 = 331432 := wheelScaledBlock_step b21 h1558
    have b23 : wheelScaledBlock 100000000 1536 23 = 395616 := wheelScaledBlock_step b22 h1559
    have b24 : wheelScaledBlock 100000000 1536 24 = 395616 := wheelScaledBlock_step b23 h1560
    have b25 : wheelScaledBlock 100000000 1536 25 = 395616 := wheelScaledBlock_step b24 h1561
    have b26 : wheelScaledBlock 100000000 1536 26 = 395616 := wheelScaledBlock_step b25 h1562
    have b27 : wheelScaledBlock 100000000 1536 27 = 395616 := wheelScaledBlock_step b26 h1563
    have b28 : wheelScaledBlock 100000000 1536 28 = 395616 := wheelScaledBlock_step b27 h1564
    have b29 : wheelScaledBlock 100000000 1536 29 = 395616 := wheelScaledBlock_step b28 h1565
    have b30 : wheelScaledBlock 100000000 1536 30 = 395616 := wheelScaledBlock_step b29 h1566
    have b31 : wheelScaledBlock 100000000 1536 31 = 459472 := wheelScaledBlock_step b30 h1567
    have b32 : wheelScaledBlock 100000000 1536 32 = 459472 := wheelScaledBlock_step b31 h1568
    have b33 : wheelScaledBlock 100000000 1536 33 = 459472 := wheelScaledBlock_step b32 h1569
    have b34 : wheelScaledBlock 100000000 1536 34 = 459472 := wheelScaledBlock_step b33 h1570
    have b35 : wheelScaledBlock 100000000 1536 35 = 523166 := wheelScaledBlock_step b34 h1571
    have b36 : wheelScaledBlock 100000000 1536 36 = 523166 := wheelScaledBlock_step b35 h1572
    have b37 : wheelScaledBlock 100000000 1536 37 = 523166 := wheelScaledBlock_step b36 h1573
    have b38 : wheelScaledBlock 100000000 1536 38 = 523166 := wheelScaledBlock_step b37 h1574
    have b39 : wheelScaledBlock 100000000 1536 39 = 523166 := wheelScaledBlock_step b38 h1575
    have b40 : wheelScaledBlock 100000000 1536 40 = 523166 := wheelScaledBlock_step b39 h1576
    have b41 : wheelScaledBlock 100000000 1536 41 = 590916 := wheelScaledBlock_step b40 h1577
    have b42 : wheelScaledBlock 100000000 1536 42 = 590916 := wheelScaledBlock_step b41 h1578
    have b43 : wheelScaledBlock 100000000 1536 43 = 654287 := wheelScaledBlock_step b42 h1579
    have b44 : wheelScaledBlock 100000000 1536 44 = 654287 := wheelScaledBlock_step b43 h1580
    have b45 : wheelScaledBlock 100000000 1536 45 = 654287 := wheelScaledBlock_step b44 h1581
    have b46 : wheelScaledBlock 100000000 1536 46 = 654287 := wheelScaledBlock_step b45 h1582
    have b47 : wheelScaledBlock 100000000 1536 47 = 717498 := wheelScaledBlock_step b46 h1583
    have b48 : wheelScaledBlock 100000000 1536 48 = 717498 := wheelScaledBlock_step b47 h1584
    have b49 : wheelScaledBlock 100000000 1536 49 = 717498 := wheelScaledBlock_step b48 h1585
    have b50 : wheelScaledBlock 100000000 1536 50 = 717498 := wheelScaledBlock_step b49 h1586
    have b51 : wheelScaledBlock 100000000 1536 51 = 717498 := wheelScaledBlock_step b50 h1587
    have b52 : wheelScaledBlock 100000000 1536 52 = 717498 := wheelScaledBlock_step b51 h1588
    have b53 : wheelScaledBlock 100000000 1536 53 = 717498 := wheelScaledBlock_step b52 h1589
    have b54 : wheelScaledBlock 100000000 1536 54 = 717498 := wheelScaledBlock_step b53 h1590
    have b55 : wheelScaledBlock 100000000 1536 55 = 783635 := wheelScaledBlock_step b54 h1591
    have b56 : wheelScaledBlock 100000000 1536 56 = 783635 := wheelScaledBlock_step b55 h1592
    have b57 : wheelScaledBlock 100000000 1536 57 = 783635 := wheelScaledBlock_step b56 h1593
    have b58 : wheelScaledBlock 100000000 1536 58 = 783635 := wheelScaledBlock_step b57 h1594
    have b59 : wheelScaledBlock 100000000 1536 59 = 783635 := wheelScaledBlock_step b58 h1595
    have b60 : wheelScaledBlock 100000000 1536 60 = 783635 := wheelScaledBlock_step b59 h1596
    have b61 : wheelScaledBlock 100000000 1536 61 = 846291 := wheelScaledBlock_step b60 h1597
    have b62 : wheelScaledBlock 100000000 1536 62 = 846291 := wheelScaledBlock_step b61 h1598
    have b63 : wheelScaledBlock 100000000 1536 63 = 846291 := wheelScaledBlock_step b62 h1599
    have b64 : wheelScaledBlock 100000000 1536 64 = 846291 := wheelScaledBlock_step b63 h1600
    exact b64

end Subcubic.Wheel210.Finite
