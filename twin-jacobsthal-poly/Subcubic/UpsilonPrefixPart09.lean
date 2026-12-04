import Subcubic.UpsilonPrefixPart07

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_09 :
    upsilonUpperBlock 100000000 1344 32 = 2196768325 ∧
    upsilonUpperBlock 100000000 1376 32 = 2116859092 ∧
    upsilonUpperBlock 100000000 1408 32 = 1648242039 ∧
    upsilonUpperBlock 100000000 1440 32 = 1934762240 ∧
    upsilonUpperBlock 100000000 1472 32 = 1957255713 ∧
    upsilonUpperBlock 100000000 1504 32 = 2111951061 ∧
    upsilonUpperBlock 100000000 1536 32 = 2092854467 ∧
    upsilonUpperBlock 100000000 1568 32 = 1788995091 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1345 : upsilonUpperTerm 100000000 1345 = 151119403 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1346 : upsilonUpperTerm 100000000 1346 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1347 : upsilonUpperTerm 100000000 1347 = 200892858 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1348 : upsilonUpperTerm 100000000 1348 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1349 : upsilonUpperTerm 100000000 1349 = 114285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1350 : upsilonUpperTerm 100000000 1350 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1351 : upsilonUpperTerm 100000000 1351 = 134722223 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1352 : upsilonUpperTerm 100000000 1352 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1353 : upsilonUpperTerm 100000000 1353 = 252000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1354 : upsilonUpperTerm 100000000 1354 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1355 : upsilonUpperTerm 100000000 1355 = 151111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1356 : upsilonUpperTerm 100000000 1356 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1357 : upsilonUpperTerm 100000000 1357 = 112852665 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1358 : upsilonUpperTerm 100000000 1358 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1359 : upsilonUpperTerm 100000000 1359 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1360 : upsilonUpperTerm 100000000 1360 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1361 : upsilonUpperTerm 100000000 1361 = 100147059 := by
      rw [upsilonUpperTerm_of_factors _ _ [1361] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1362 : upsilonUpperTerm 100000000 1362 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1363 : upsilonUpperTerm 100000000 1363 = 111801243 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1364 : upsilonUpperTerm 100000000 1364 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1365 : upsilonUpperTerm 100000000 1365 = 466666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1366 : upsilonUpperTerm 100000000 1366 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1367 : upsilonUpperTerm 100000000 1367 = 100146413 := by
      rw [upsilonUpperTerm_of_factors _ _ [1367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1368 : upsilonUpperTerm 100000000 1368 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1369 : upsilonUpperTerm 100000000 1369 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1370 : upsilonUpperTerm 100000000 1370 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1371 : upsilonUpperTerm 100000000 1371 = 200877193 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1372 : upsilonUpperTerm 100000000 1372 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1373 : upsilonUpperTerm 100000000 1373 = 100145773 := by
      rw [upsilonUpperTerm_of_factors _ _ [1373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1374 : upsilonUpperTerm 100000000 1374 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1375 : upsilonUpperTerm 100000000 1375 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1376 : upsilonUpperTerm 100000000 1376 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1344 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1344 1 = 151119403 := upsilonUpperBlock_step b0 h1345
    have b2 : upsilonUpperBlock 100000000 1344 2 = 151119403 := upsilonUpperBlock_step b1 h1346
    have b3 : upsilonUpperBlock 100000000 1344 3 = 352012261 := upsilonUpperBlock_step b2 h1347
    have b4 : upsilonUpperBlock 100000000 1344 4 = 352012261 := upsilonUpperBlock_step b3 h1348
    have b5 : upsilonUpperBlock 100000000 1344 5 = 466297976 := upsilonUpperBlock_step b4 h1349
    have b6 : upsilonUpperBlock 100000000 1344 6 = 466297976 := upsilonUpperBlock_step b5 h1350
    have b7 : upsilonUpperBlock 100000000 1344 7 = 601020199 := upsilonUpperBlock_step b6 h1351
    have b8 : upsilonUpperBlock 100000000 1344 8 = 601020199 := upsilonUpperBlock_step b7 h1352
    have b9 : upsilonUpperBlock 100000000 1344 9 = 853020200 := upsilonUpperBlock_step b8 h1353
    have b10 : upsilonUpperBlock 100000000 1344 10 = 853020200 := upsilonUpperBlock_step b9 h1354
    have b11 : upsilonUpperBlock 100000000 1344 11 = 1004131312 := upsilonUpperBlock_step b10 h1355
    have b12 : upsilonUpperBlock 100000000 1344 12 = 1004131312 := upsilonUpperBlock_step b11 h1356
    have b13 : upsilonUpperBlock 100000000 1344 13 = 1116983977 := upsilonUpperBlock_step b12 h1357
    have b14 : upsilonUpperBlock 100000000 1344 14 = 1116983977 := upsilonUpperBlock_step b13 h1358
    have b15 : upsilonUpperBlock 100000000 1344 15 = 1116983977 := upsilonUpperBlock_step b14 h1359
    have b16 : upsilonUpperBlock 100000000 1344 16 = 1116983977 := upsilonUpperBlock_step b15 h1360
    have b17 : upsilonUpperBlock 100000000 1344 17 = 1217131036 := upsilonUpperBlock_step b16 h1361
    have b18 : upsilonUpperBlock 100000000 1344 18 = 1217131036 := upsilonUpperBlock_step b17 h1362
    have b19 : upsilonUpperBlock 100000000 1344 19 = 1328932279 := upsilonUpperBlock_step b18 h1363
    have b20 : upsilonUpperBlock 100000000 1344 20 = 1328932279 := upsilonUpperBlock_step b19 h1364
    have b21 : upsilonUpperBlock 100000000 1344 21 = 1795598946 := upsilonUpperBlock_step b20 h1365
    have b22 : upsilonUpperBlock 100000000 1344 22 = 1795598946 := upsilonUpperBlock_step b21 h1366
    have b23 : upsilonUpperBlock 100000000 1344 23 = 1895745359 := upsilonUpperBlock_step b22 h1367
    have b24 : upsilonUpperBlock 100000000 1344 24 = 1895745359 := upsilonUpperBlock_step b23 h1368
    have b25 : upsilonUpperBlock 100000000 1344 25 = 1895745359 := upsilonUpperBlock_step b24 h1369
    have b26 : upsilonUpperBlock 100000000 1344 26 = 1895745359 := upsilonUpperBlock_step b25 h1370
    have b27 : upsilonUpperBlock 100000000 1344 27 = 2096622552 := upsilonUpperBlock_step b26 h1371
    have b28 : upsilonUpperBlock 100000000 1344 28 = 2096622552 := upsilonUpperBlock_step b27 h1372
    have b29 : upsilonUpperBlock 100000000 1344 29 = 2196768325 := upsilonUpperBlock_step b28 h1373
    have b30 : upsilonUpperBlock 100000000 1344 30 = 2196768325 := upsilonUpperBlock_step b29 h1374
    have b31 : upsilonUpperBlock 100000000 1344 31 = 2196768325 := upsilonUpperBlock_step b30 h1375
    have b32 : upsilonUpperBlock 100000000 1344 32 = 2196768325 := upsilonUpperBlock_step b31 h1376
    exact b32
  ·
    have h1377 : upsilonUpperTerm 100000000 1377 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1378 : upsilonUpperTerm 100000000 1378 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1379 : upsilonUpperTerm 100000000 1379 = 134693878 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1380 : upsilonUpperTerm 100000000 1380 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1381 : upsilonUpperTerm 100000000 1381 = 100144928 := by
      rw [upsilonUpperTerm_of_factors _ _ [1381] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1382 : upsilonUpperTerm 100000000 1382 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1383 : upsilonUpperTerm 100000000 1383 = 200869566 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1384 : upsilonUpperTerm 100000000 1384 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1385 : upsilonUpperTerm 100000000 1385 = 151086957 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1386 : upsilonUpperTerm 100000000 1386 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1387 : upsilonUpperTerm 100000000 1387 = 114197531 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1388 : upsilonUpperTerm 100000000 1388 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1389 : upsilonUpperTerm 100000000 1389 = 200865801 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1390 : upsilonUpperTerm 100000000 1390 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1391 : upsilonUpperTerm 100000000 1391 = 118867925 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1392 : upsilonUpperTerm 100000000 1392 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1393 : upsilonUpperTerm 100000000 1393 = 134680135 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1394 : upsilonUpperTerm 100000000 1394 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1395 : upsilonUpperTerm 100000000 1395 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1396 : upsilonUpperTerm 100000000 1396 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1397 : upsilonUpperTerm 100000000 1397 = 121904762 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1398 : upsilonUpperTerm 100000000 1398 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1399 : upsilonUpperTerm 100000000 1399 = 100143062 := by
      rw [upsilonUpperTerm_of_factors _ _ [1399] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1400 : upsilonUpperTerm 100000000 1400 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1401 : upsilonUpperTerm 100000000 1401 = 200858370 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1402 : upsilonUpperTerm 100000000 1402 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1403 : upsilonUpperTerm 100000000 1403 = 112727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1404 : upsilonUpperTerm 100000000 1404 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1405 : upsilonUpperTerm 100000000 1405 = 151071429 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1406 : upsilonUpperTerm 100000000 1406 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1407 : upsilonUpperTerm 100000000 1407 = 274747475 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1408 : upsilonUpperTerm 100000000 1408 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1376 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1376 1 = 0 := upsilonUpperBlock_step b0 h1377
    have b2 : upsilonUpperBlock 100000000 1376 2 = 0 := upsilonUpperBlock_step b1 h1378
    have b3 : upsilonUpperBlock 100000000 1376 3 = 134693878 := upsilonUpperBlock_step b2 h1379
    have b4 : upsilonUpperBlock 100000000 1376 4 = 134693878 := upsilonUpperBlock_step b3 h1380
    have b5 : upsilonUpperBlock 100000000 1376 5 = 234838806 := upsilonUpperBlock_step b4 h1381
    have b6 : upsilonUpperBlock 100000000 1376 6 = 234838806 := upsilonUpperBlock_step b5 h1382
    have b7 : upsilonUpperBlock 100000000 1376 7 = 435708372 := upsilonUpperBlock_step b6 h1383
    have b8 : upsilonUpperBlock 100000000 1376 8 = 435708372 := upsilonUpperBlock_step b7 h1384
    have b9 : upsilonUpperBlock 100000000 1376 9 = 586795329 := upsilonUpperBlock_step b8 h1385
    have b10 : upsilonUpperBlock 100000000 1376 10 = 586795329 := upsilonUpperBlock_step b9 h1386
    have b11 : upsilonUpperBlock 100000000 1376 11 = 700992860 := upsilonUpperBlock_step b10 h1387
    have b12 : upsilonUpperBlock 100000000 1376 12 = 700992860 := upsilonUpperBlock_step b11 h1388
    have b13 : upsilonUpperBlock 100000000 1376 13 = 901858661 := upsilonUpperBlock_step b12 h1389
    have b14 : upsilonUpperBlock 100000000 1376 14 = 901858661 := upsilonUpperBlock_step b13 h1390
    have b15 : upsilonUpperBlock 100000000 1376 15 = 1020726586 := upsilonUpperBlock_step b14 h1391
    have b16 : upsilonUpperBlock 100000000 1376 16 = 1020726586 := upsilonUpperBlock_step b15 h1392
    have b17 : upsilonUpperBlock 100000000 1376 17 = 1155406721 := upsilonUpperBlock_step b16 h1393
    have b18 : upsilonUpperBlock 100000000 1376 18 = 1155406721 := upsilonUpperBlock_step b17 h1394
    have b19 : upsilonUpperBlock 100000000 1376 19 = 1155406721 := upsilonUpperBlock_step b18 h1395
    have b20 : upsilonUpperBlock 100000000 1376 20 = 1155406721 := upsilonUpperBlock_step b19 h1396
    have b21 : upsilonUpperBlock 100000000 1376 21 = 1277311483 := upsilonUpperBlock_step b20 h1397
    have b22 : upsilonUpperBlock 100000000 1376 22 = 1277311483 := upsilonUpperBlock_step b21 h1398
    have b23 : upsilonUpperBlock 100000000 1376 23 = 1377454545 := upsilonUpperBlock_step b22 h1399
    have b24 : upsilonUpperBlock 100000000 1376 24 = 1377454545 := upsilonUpperBlock_step b23 h1400
    have b25 : upsilonUpperBlock 100000000 1376 25 = 1578312915 := upsilonUpperBlock_step b24 h1401
    have b26 : upsilonUpperBlock 100000000 1376 26 = 1578312915 := upsilonUpperBlock_step b25 h1402
    have b27 : upsilonUpperBlock 100000000 1376 27 = 1691040188 := upsilonUpperBlock_step b26 h1403
    have b28 : upsilonUpperBlock 100000000 1376 28 = 1691040188 := upsilonUpperBlock_step b27 h1404
    have b29 : upsilonUpperBlock 100000000 1376 29 = 1842111617 := upsilonUpperBlock_step b28 h1405
    have b30 : upsilonUpperBlock 100000000 1376 30 = 1842111617 := upsilonUpperBlock_step b29 h1406
    have b31 : upsilonUpperBlock 100000000 1376 31 = 2116859092 := upsilonUpperBlock_step b30 h1407
    have b32 : upsilonUpperBlock 100000000 1376 32 = 2116859092 := upsilonUpperBlock_step b31 h1408
    exact b32
  ·
    have h1409 : upsilonUpperTerm 100000000 1409 = 100142046 := by
      rw [upsilonUpperTerm_of_factors _ _ [1409] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1410 : upsilonUpperTerm 100000000 1410 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1411 : upsilonUpperTerm 100000000 1411 = 115243903 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1412 : upsilonUpperTerm 100000000 1412 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1413 : upsilonUpperTerm 100000000 1413 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1414 : upsilonUpperTerm 100000000 1414 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1415 : upsilonUpperTerm 100000000 1415 = 151063830 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1416 : upsilonUpperTerm 100000000 1416 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1417 : upsilonUpperTerm 100000000 1417 = 118827161 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1418 : upsilonUpperTerm 100000000 1418 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1419 : upsilonUpperTerm 100000000 1419 = 251428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1420 : upsilonUpperTerm 100000000 1420 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1421 : upsilonUpperTerm 100000000 1421 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1422 : upsilonUpperTerm 100000000 1422 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1423 : upsilonUpperTerm 100000000 1423 = 100140647 := by
      rw [upsilonUpperTerm_of_factors _ _ [1423] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1424 : upsilonUpperTerm 100000000 1424 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1425 : upsilonUpperTerm 100000000 1425 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1426 : upsilonUpperTerm 100000000 1426 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1427 : upsilonUpperTerm 100000000 1427 = 100140253 := by
      rw [upsilonUpperTerm_of_factors _ _ [1427] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1428 : upsilonUpperTerm 100000000 1428 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1429 : upsilonUpperTerm 100000000 1429 = 100140057 := by
      rw [upsilonUpperTerm_of_factors _ _ [1429] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1430 : upsilonUpperTerm 100000000 1430 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1431 : upsilonUpperTerm 100000000 1431 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1432 : upsilonUpperTerm 100000000 1432 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1433 : upsilonUpperTerm 100000000 1433 = 100139665 := by
      rw [upsilonUpperTerm_of_factors _ _ [1433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1434 : upsilonUpperTerm 100000000 1434 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1435 : upsilonUpperTerm 100000000 1435 = 210000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1436 : upsilonUpperTerm 100000000 1436 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1437 : upsilonUpperTerm 100000000 1437 = 200836821 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,479] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1438 : upsilonUpperTerm 100000000 1438 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1439 : upsilonUpperTerm 100000000 1439 = 100139083 := by
      rw [upsilonUpperTerm_of_factors _ _ [1439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1440 : upsilonUpperTerm 100000000 1440 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1408 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1408 1 = 100142046 := upsilonUpperBlock_step b0 h1409
    have b2 : upsilonUpperBlock 100000000 1408 2 = 100142046 := upsilonUpperBlock_step b1 h1410
    have b3 : upsilonUpperBlock 100000000 1408 3 = 215385949 := upsilonUpperBlock_step b2 h1411
    have b4 : upsilonUpperBlock 100000000 1408 4 = 215385949 := upsilonUpperBlock_step b3 h1412
    have b5 : upsilonUpperBlock 100000000 1408 5 = 215385949 := upsilonUpperBlock_step b4 h1413
    have b6 : upsilonUpperBlock 100000000 1408 6 = 215385949 := upsilonUpperBlock_step b5 h1414
    have b7 : upsilonUpperBlock 100000000 1408 7 = 366449779 := upsilonUpperBlock_step b6 h1415
    have b8 : upsilonUpperBlock 100000000 1408 8 = 366449779 := upsilonUpperBlock_step b7 h1416
    have b9 : upsilonUpperBlock 100000000 1408 9 = 485276940 := upsilonUpperBlock_step b8 h1417
    have b10 : upsilonUpperBlock 100000000 1408 10 = 485276940 := upsilonUpperBlock_step b9 h1418
    have b11 : upsilonUpperBlock 100000000 1408 11 = 736705512 := upsilonUpperBlock_step b10 h1419
    have b12 : upsilonUpperBlock 100000000 1408 12 = 736705512 := upsilonUpperBlock_step b11 h1420
    have b13 : upsilonUpperBlock 100000000 1408 13 = 736705512 := upsilonUpperBlock_step b12 h1421
    have b14 : upsilonUpperBlock 100000000 1408 14 = 736705512 := upsilonUpperBlock_step b13 h1422
    have b15 : upsilonUpperBlock 100000000 1408 15 = 836846159 := upsilonUpperBlock_step b14 h1423
    have b16 : upsilonUpperBlock 100000000 1408 16 = 836846159 := upsilonUpperBlock_step b15 h1424
    have b17 : upsilonUpperBlock 100000000 1408 17 = 836846159 := upsilonUpperBlock_step b16 h1425
    have b18 : upsilonUpperBlock 100000000 1408 18 = 836846159 := upsilonUpperBlock_step b17 h1426
    have b19 : upsilonUpperBlock 100000000 1408 19 = 936986412 := upsilonUpperBlock_step b18 h1427
    have b20 : upsilonUpperBlock 100000000 1408 20 = 936986412 := upsilonUpperBlock_step b19 h1428
    have b21 : upsilonUpperBlock 100000000 1408 21 = 1037126469 := upsilonUpperBlock_step b20 h1429
    have b22 : upsilonUpperBlock 100000000 1408 22 = 1037126469 := upsilonUpperBlock_step b21 h1430
    have b23 : upsilonUpperBlock 100000000 1408 23 = 1037126469 := upsilonUpperBlock_step b22 h1431
    have b24 : upsilonUpperBlock 100000000 1408 24 = 1037126469 := upsilonUpperBlock_step b23 h1432
    have b25 : upsilonUpperBlock 100000000 1408 25 = 1137266134 := upsilonUpperBlock_step b24 h1433
    have b26 : upsilonUpperBlock 100000000 1408 26 = 1137266134 := upsilonUpperBlock_step b25 h1434
    have b27 : upsilonUpperBlock 100000000 1408 27 = 1347266135 := upsilonUpperBlock_step b26 h1435
    have b28 : upsilonUpperBlock 100000000 1408 28 = 1347266135 := upsilonUpperBlock_step b27 h1436
    have b29 : upsilonUpperBlock 100000000 1408 29 = 1548102956 := upsilonUpperBlock_step b28 h1437
    have b30 : upsilonUpperBlock 100000000 1408 30 = 1548102956 := upsilonUpperBlock_step b29 h1438
    have b31 : upsilonUpperBlock 100000000 1408 31 = 1648242039 := upsilonUpperBlock_step b30 h1439
    have b32 : upsilonUpperBlock 100000000 1408 32 = 1648242039 := upsilonUpperBlock_step b31 h1440
    exact b32
  ·
    have h1441 : upsilonUpperTerm 100000000 1441 = 121846154 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1442 : upsilonUpperTerm 100000000 1442 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1443 : upsilonUpperTerm 100000000 1443 = 246296297 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1444 : upsilonUpperTerm 100000000 1444 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1445 : upsilonUpperTerm 100000000 1445 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1446 : upsilonUpperTerm 100000000 1446 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1447 : upsilonUpperTerm 100000000 1447 = 100138313 := by
      rw [upsilonUpperTerm_of_factors _ _ [1447] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1448 : upsilonUpperTerm 100000000 1448 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1449 : upsilonUpperTerm 100000000 1449 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1450 : upsilonUpperTerm 100000000 1450 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1451 : upsilonUpperTerm 100000000 1451 = 100137932 := by
      rw [upsilonUpperTerm_of_factors _ _ [1451] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1452 : upsilonUpperTerm 100000000 1452 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1453 : upsilonUpperTerm 100000000 1453 = 100137742 := by
      rw [upsilonUpperTerm_of_factors _ _ [1453] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1454 : upsilonUpperTerm 100000000 1454 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1455 : upsilonUpperTerm 100000000 1455 = 306250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1456 : upsilonUpperTerm 100000000 1456 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1457 : upsilonUpperTerm 100000000 1457 = 111304348 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1458 : upsilonUpperTerm 100000000 1458 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1459 : upsilonUpperTerm 100000000 1459 = 100137175 := by
      rw [upsilonUpperTerm_of_factors _ _ [1459] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1460 : upsilonUpperTerm 100000000 1460 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1461 : upsilonUpperTerm 100000000 1461 = 200823046 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1462 : upsilonUpperTerm 100000000 1462 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1463 : upsilonUpperTerm 100000000 1463 = 177777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1464 : upsilonUpperTerm 100000000 1464 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1465 : upsilonUpperTerm 100000000 1465 = 151027398 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1466 : upsilonUpperTerm 100000000 1466 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1467 : upsilonUpperTerm 100000000 1467 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1468 : upsilonUpperTerm 100000000 1468 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1469 : upsilonUpperTerm 100000000 1469 = 118750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1470 : upsilonUpperTerm 100000000 1470 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1471 : upsilonUpperTerm 100000000 1471 = 100136055 := by
      rw [upsilonUpperTerm_of_factors _ _ [1471] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1472 : upsilonUpperTerm 100000000 1472 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1440 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1440 1 = 121846154 := upsilonUpperBlock_step b0 h1441
    have b2 : upsilonUpperBlock 100000000 1440 2 = 121846154 := upsilonUpperBlock_step b1 h1442
    have b3 : upsilonUpperBlock 100000000 1440 3 = 368142451 := upsilonUpperBlock_step b2 h1443
    have b4 : upsilonUpperBlock 100000000 1440 4 = 368142451 := upsilonUpperBlock_step b3 h1444
    have b5 : upsilonUpperBlock 100000000 1440 5 = 368142451 := upsilonUpperBlock_step b4 h1445
    have b6 : upsilonUpperBlock 100000000 1440 6 = 368142451 := upsilonUpperBlock_step b5 h1446
    have b7 : upsilonUpperBlock 100000000 1440 7 = 468280764 := upsilonUpperBlock_step b6 h1447
    have b8 : upsilonUpperBlock 100000000 1440 8 = 468280764 := upsilonUpperBlock_step b7 h1448
    have b9 : upsilonUpperBlock 100000000 1440 9 = 468280764 := upsilonUpperBlock_step b8 h1449
    have b10 : upsilonUpperBlock 100000000 1440 10 = 468280764 := upsilonUpperBlock_step b9 h1450
    have b11 : upsilonUpperBlock 100000000 1440 11 = 568418696 := upsilonUpperBlock_step b10 h1451
    have b12 : upsilonUpperBlock 100000000 1440 12 = 568418696 := upsilonUpperBlock_step b11 h1452
    have b13 : upsilonUpperBlock 100000000 1440 13 = 668556438 := upsilonUpperBlock_step b12 h1453
    have b14 : upsilonUpperBlock 100000000 1440 14 = 668556438 := upsilonUpperBlock_step b13 h1454
    have b15 : upsilonUpperBlock 100000000 1440 15 = 974806439 := upsilonUpperBlock_step b14 h1455
    have b16 : upsilonUpperBlock 100000000 1440 16 = 974806439 := upsilonUpperBlock_step b15 h1456
    have b17 : upsilonUpperBlock 100000000 1440 17 = 1086110787 := upsilonUpperBlock_step b16 h1457
    have b18 : upsilonUpperBlock 100000000 1440 18 = 1086110787 := upsilonUpperBlock_step b17 h1458
    have b19 : upsilonUpperBlock 100000000 1440 19 = 1186247962 := upsilonUpperBlock_step b18 h1459
    have b20 : upsilonUpperBlock 100000000 1440 20 = 1186247962 := upsilonUpperBlock_step b19 h1460
    have b21 : upsilonUpperBlock 100000000 1440 21 = 1387071008 := upsilonUpperBlock_step b20 h1461
    have b22 : upsilonUpperBlock 100000000 1440 22 = 1387071008 := upsilonUpperBlock_step b21 h1462
    have b23 : upsilonUpperBlock 100000000 1440 23 = 1564848786 := upsilonUpperBlock_step b22 h1463
    have b24 : upsilonUpperBlock 100000000 1440 24 = 1564848786 := upsilonUpperBlock_step b23 h1464
    have b25 : upsilonUpperBlock 100000000 1440 25 = 1715876184 := upsilonUpperBlock_step b24 h1465
    have b26 : upsilonUpperBlock 100000000 1440 26 = 1715876184 := upsilonUpperBlock_step b25 h1466
    have b27 : upsilonUpperBlock 100000000 1440 27 = 1715876184 := upsilonUpperBlock_step b26 h1467
    have b28 : upsilonUpperBlock 100000000 1440 28 = 1715876184 := upsilonUpperBlock_step b27 h1468
    have b29 : upsilonUpperBlock 100000000 1440 29 = 1834626185 := upsilonUpperBlock_step b28 h1469
    have b30 : upsilonUpperBlock 100000000 1440 30 = 1834626185 := upsilonUpperBlock_step b29 h1470
    have b31 : upsilonUpperBlock 100000000 1440 31 = 1934762240 := upsilonUpperBlock_step b30 h1471
    have b32 : upsilonUpperBlock 100000000 1440 32 = 1934762240 := upsilonUpperBlock_step b31 h1472
    exact b32
  ·
    have h1473 : upsilonUpperTerm 100000000 1473 = 200816327 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,491] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1474 : upsilonUpperTerm 100000000 1474 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1475 : upsilonUpperTerm 100000000 1475 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1476 : upsilonUpperTerm 100000000 1476 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1477 : upsilonUpperTerm 100000000 1477 = 134603175 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1478 : upsilonUpperTerm 100000000 1478 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1479 : upsilonUpperTerm 100000000 1479 = 241071429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1480 : upsilonUpperTerm 100000000 1480 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1481 : upsilonUpperTerm 100000000 1481 = 100135136 := by
      rw [upsilonUpperTerm_of_factors _ _ [1481] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1482 : upsilonUpperTerm 100000000 1482 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1483 : upsilonUpperTerm 100000000 1483 = 100134953 := by
      rw [upsilonUpperTerm_of_factors _ _ [1483] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1484 : upsilonUpperTerm 100000000 1484 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1485 : upsilonUpperTerm 100000000 1485 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1486 : upsilonUpperTerm 100000000 1486 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1487 : upsilonUpperTerm 100000000 1487 = 100134590 := by
      rw [upsilonUpperTerm_of_factors _ _ [1487] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1488 : upsilonUpperTerm 100000000 1488 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1489 : upsilonUpperTerm 100000000 1489 = 100134409 := by
      rw [upsilonUpperTerm_of_factors _ _ [1489] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1490 : upsilonUpperTerm 100000000 1490 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1491 : upsilonUpperTerm 100000000 1491 = 274285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1492 : upsilonUpperTerm 100000000 1492 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1493 : upsilonUpperTerm 100000000 1493 = 100134049 := by
      rw [upsilonUpperTerm_of_factors _ _ [1493] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1494 : upsilonUpperTerm 100000000 1494 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1495 : upsilonUpperTerm 100000000 1495 = 190909091 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1496 : upsilonUpperTerm 100000000 1496 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1497 : upsilonUpperTerm 100000000 1497 = 200803213 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1498 : upsilonUpperTerm 100000000 1498 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1499 : upsilonUpperTerm 100000000 1499 = 100133512 := by
      rw [upsilonUpperTerm_of_factors _ _ [1499] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1500 : upsilonUpperTerm 100000000 1500 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1501 : upsilonUpperTerm 100000000 1501 = 113960114 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1502 : upsilonUpperTerm 100000000 1502 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1503 : upsilonUpperTerm 100000000 1503 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1504 : upsilonUpperTerm 100000000 1504 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1472 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1472 1 = 200816327 := upsilonUpperBlock_step b0 h1473
    have b2 : upsilonUpperBlock 100000000 1472 2 = 200816327 := upsilonUpperBlock_step b1 h1474
    have b3 : upsilonUpperBlock 100000000 1472 3 = 200816327 := upsilonUpperBlock_step b2 h1475
    have b4 : upsilonUpperBlock 100000000 1472 4 = 200816327 := upsilonUpperBlock_step b3 h1476
    have b5 : upsilonUpperBlock 100000000 1472 5 = 335419502 := upsilonUpperBlock_step b4 h1477
    have b6 : upsilonUpperBlock 100000000 1472 6 = 335419502 := upsilonUpperBlock_step b5 h1478
    have b7 : upsilonUpperBlock 100000000 1472 7 = 576490931 := upsilonUpperBlock_step b6 h1479
    have b8 : upsilonUpperBlock 100000000 1472 8 = 576490931 := upsilonUpperBlock_step b7 h1480
    have b9 : upsilonUpperBlock 100000000 1472 9 = 676626067 := upsilonUpperBlock_step b8 h1481
    have b10 : upsilonUpperBlock 100000000 1472 10 = 676626067 := upsilonUpperBlock_step b9 h1482
    have b11 : upsilonUpperBlock 100000000 1472 11 = 776761020 := upsilonUpperBlock_step b10 h1483
    have b12 : upsilonUpperBlock 100000000 1472 12 = 776761020 := upsilonUpperBlock_step b11 h1484
    have b13 : upsilonUpperBlock 100000000 1472 13 = 776761020 := upsilonUpperBlock_step b12 h1485
    have b14 : upsilonUpperBlock 100000000 1472 14 = 776761020 := upsilonUpperBlock_step b13 h1486
    have b15 : upsilonUpperBlock 100000000 1472 15 = 876895610 := upsilonUpperBlock_step b14 h1487
    have b16 : upsilonUpperBlock 100000000 1472 16 = 876895610 := upsilonUpperBlock_step b15 h1488
    have b17 : upsilonUpperBlock 100000000 1472 17 = 977030019 := upsilonUpperBlock_step b16 h1489
    have b18 : upsilonUpperBlock 100000000 1472 18 = 977030019 := upsilonUpperBlock_step b17 h1490
    have b19 : upsilonUpperBlock 100000000 1472 19 = 1251315734 := upsilonUpperBlock_step b18 h1491
    have b20 : upsilonUpperBlock 100000000 1472 20 = 1251315734 := upsilonUpperBlock_step b19 h1492
    have b21 : upsilonUpperBlock 100000000 1472 21 = 1351449783 := upsilonUpperBlock_step b20 h1493
    have b22 : upsilonUpperBlock 100000000 1472 22 = 1351449783 := upsilonUpperBlock_step b21 h1494
    have b23 : upsilonUpperBlock 100000000 1472 23 = 1542358874 := upsilonUpperBlock_step b22 h1495
    have b24 : upsilonUpperBlock 100000000 1472 24 = 1542358874 := upsilonUpperBlock_step b23 h1496
    have b25 : upsilonUpperBlock 100000000 1472 25 = 1743162087 := upsilonUpperBlock_step b24 h1497
    have b26 : upsilonUpperBlock 100000000 1472 26 = 1743162087 := upsilonUpperBlock_step b25 h1498
    have b27 : upsilonUpperBlock 100000000 1472 27 = 1843295599 := upsilonUpperBlock_step b26 h1499
    have b28 : upsilonUpperBlock 100000000 1472 28 = 1843295599 := upsilonUpperBlock_step b27 h1500
    have b29 : upsilonUpperBlock 100000000 1472 29 = 1957255713 := upsilonUpperBlock_step b28 h1501
    have b30 : upsilonUpperBlock 100000000 1472 30 = 1957255713 := upsilonUpperBlock_step b29 h1502
    have b31 : upsilonUpperBlock 100000000 1472 31 = 1957255713 := upsilonUpperBlock_step b30 h1503
    have b32 : upsilonUpperBlock 100000000 1472 32 = 1957255713 := upsilonUpperBlock_step b31 h1504
    exact b32
  ·
    have h1505 : upsilonUpperTerm 100000000 1505 = 209523810 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1506 : upsilonUpperTerm 100000000 1506 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1507 : upsilonUpperTerm 100000000 1507 = 121764706 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1508 : upsilonUpperTerm 100000000 1508 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1509 : upsilonUpperTerm 100000000 1509 = 200796813 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,503] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1510 : upsilonUpperTerm 100000000 1510 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1511 : upsilonUpperTerm 100000000 1511 = 100132451 := by
      rw [upsilonUpperTerm_of_factors _ _ [1511] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1512 : upsilonUpperTerm 100000000 1512 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1513 : upsilonUpperTerm 100000000 1513 = 115056819 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1514 : upsilonUpperTerm 100000000 1514 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1515 : upsilonUpperTerm 100000000 1515 = 306000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1516 : upsilonUpperTerm 100000000 1516 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1517 : upsilonUpperTerm 100000000 1517 = 110833334 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1518 : upsilonUpperTerm 100000000 1518 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1519 : upsilonUpperTerm 100000000 1519 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1520 : upsilonUpperTerm 100000000 1520 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1521 : upsilonUpperTerm 100000000 1521 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1522 : upsilonUpperTerm 100000000 1522 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1523 : upsilonUpperTerm 100000000 1523 = 100131407 := by
      rw [upsilonUpperTerm_of_factors _ _ [1523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1524 : upsilonUpperTerm 100000000 1524 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1525 : upsilonUpperTerm 100000000 1525 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1526 : upsilonUpperTerm 100000000 1526 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1527 : upsilonUpperTerm 100000000 1527 = 200787402 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1528 : upsilonUpperTerm 100000000 1528 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1529 : upsilonUpperTerm 100000000 1529 = 121739131 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1530 : upsilonUpperTerm 100000000 1530 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1531 : upsilonUpperTerm 100000000 1531 = 100130719 := by
      rw [upsilonUpperTerm_of_factors _ _ [1531] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1532 : upsilonUpperTerm 100000000 1532 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1533 : upsilonUpperTerm 100000000 1533 = 274074075 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1534 : upsilonUpperTerm 100000000 1534 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1535 : upsilonUpperTerm 100000000 1535 = 150980393 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1536 : upsilonUpperTerm 100000000 1536 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1504 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1504 1 = 209523810 := upsilonUpperBlock_step b0 h1505
    have b2 : upsilonUpperBlock 100000000 1504 2 = 209523810 := upsilonUpperBlock_step b1 h1506
    have b3 : upsilonUpperBlock 100000000 1504 3 = 331288516 := upsilonUpperBlock_step b2 h1507
    have b4 : upsilonUpperBlock 100000000 1504 4 = 331288516 := upsilonUpperBlock_step b3 h1508
    have b5 : upsilonUpperBlock 100000000 1504 5 = 532085329 := upsilonUpperBlock_step b4 h1509
    have b6 : upsilonUpperBlock 100000000 1504 6 = 532085329 := upsilonUpperBlock_step b5 h1510
    have b7 : upsilonUpperBlock 100000000 1504 7 = 632217780 := upsilonUpperBlock_step b6 h1511
    have b8 : upsilonUpperBlock 100000000 1504 8 = 632217780 := upsilonUpperBlock_step b7 h1512
    have b9 : upsilonUpperBlock 100000000 1504 9 = 747274599 := upsilonUpperBlock_step b8 h1513
    have b10 : upsilonUpperBlock 100000000 1504 10 = 747274599 := upsilonUpperBlock_step b9 h1514
    have b11 : upsilonUpperBlock 100000000 1504 11 = 1053274600 := upsilonUpperBlock_step b10 h1515
    have b12 : upsilonUpperBlock 100000000 1504 12 = 1053274600 := upsilonUpperBlock_step b11 h1516
    have b13 : upsilonUpperBlock 100000000 1504 13 = 1164107934 := upsilonUpperBlock_step b12 h1517
    have b14 : upsilonUpperBlock 100000000 1504 14 = 1164107934 := upsilonUpperBlock_step b13 h1518
    have b15 : upsilonUpperBlock 100000000 1504 15 = 1164107934 := upsilonUpperBlock_step b14 h1519
    have b16 : upsilonUpperBlock 100000000 1504 16 = 1164107934 := upsilonUpperBlock_step b15 h1520
    have b17 : upsilonUpperBlock 100000000 1504 17 = 1164107934 := upsilonUpperBlock_step b16 h1521
    have b18 : upsilonUpperBlock 100000000 1504 18 = 1164107934 := upsilonUpperBlock_step b17 h1522
    have b19 : upsilonUpperBlock 100000000 1504 19 = 1264239341 := upsilonUpperBlock_step b18 h1523
    have b20 : upsilonUpperBlock 100000000 1504 20 = 1264239341 := upsilonUpperBlock_step b19 h1524
    have b21 : upsilonUpperBlock 100000000 1504 21 = 1264239341 := upsilonUpperBlock_step b20 h1525
    have b22 : upsilonUpperBlock 100000000 1504 22 = 1264239341 := upsilonUpperBlock_step b21 h1526
    have b23 : upsilonUpperBlock 100000000 1504 23 = 1465026743 := upsilonUpperBlock_step b22 h1527
    have b24 : upsilonUpperBlock 100000000 1504 24 = 1465026743 := upsilonUpperBlock_step b23 h1528
    have b25 : upsilonUpperBlock 100000000 1504 25 = 1586765874 := upsilonUpperBlock_step b24 h1529
    have b26 : upsilonUpperBlock 100000000 1504 26 = 1586765874 := upsilonUpperBlock_step b25 h1530
    have b27 : upsilonUpperBlock 100000000 1504 27 = 1686896593 := upsilonUpperBlock_step b26 h1531
    have b28 : upsilonUpperBlock 100000000 1504 28 = 1686896593 := upsilonUpperBlock_step b27 h1532
    have b29 : upsilonUpperBlock 100000000 1504 29 = 1960970668 := upsilonUpperBlock_step b28 h1533
    have b30 : upsilonUpperBlock 100000000 1504 30 = 1960970668 := upsilonUpperBlock_step b29 h1534
    have b31 : upsilonUpperBlock 100000000 1504 31 = 2111951061 := upsilonUpperBlock_step b30 h1535
    have b32 : upsilonUpperBlock 100000000 1504 32 = 2111951061 := upsilonUpperBlock_step b31 h1536
    exact b32
  ·
    have h1537 : upsilonUpperTerm 100000000 1537 = 111263737 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1538 : upsilonUpperTerm 100000000 1538 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1539 : upsilonUpperTerm 100000000 1539 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1540 : upsilonUpperTerm 100000000 1540 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1541 : upsilonUpperTerm 100000000 1541 = 112396695 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1542 : upsilonUpperTerm 100000000 1542 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1543 : upsilonUpperTerm 100000000 1543 = 100129702 := by
      rw [upsilonUpperTerm_of_factors _ _ [1543] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1544 : upsilonUpperTerm 100000000 1544 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1545 : upsilonUpperTerm 100000000 1545 = 305882353 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1546 : upsilonUpperTerm 100000000 1546 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1547 : upsilonUpperTerm 100000000 1547 = 175000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1548 : upsilonUpperTerm 100000000 1548 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1549 : upsilonUpperTerm 100000000 1549 = 100129199 := by
      rw [upsilonUpperTerm_of_factors _ _ [1549] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1550 : upsilonUpperTerm 100000000 1550 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1551 : upsilonUpperTerm 100000000 1551 = 250434783 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1552 : upsilonUpperTerm 100000000 1552 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1553 : upsilonUpperTerm 100000000 1553 = 100128866 := by
      rw [upsilonUpperTerm_of_factors _ _ [1553] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1554 : upsilonUpperTerm 100000000 1554 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1555 : upsilonUpperTerm 100000000 1555 = 150967742 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1556 : upsilonUpperTerm 100000000 1556 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1557 : upsilonUpperTerm 100000000 1557 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1558 : upsilonUpperTerm 100000000 1558 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1559 : upsilonUpperTerm 100000000 1559 = 100128370 := by
      rw [upsilonUpperTerm_of_factors _ _ [1559] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1560 : upsilonUpperTerm 100000000 1560 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1561 : upsilonUpperTerm 100000000 1561 = 134534535 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1562 : upsilonUpperTerm 100000000 1562 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1563 : upsilonUpperTerm 100000000 1563 = 200769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1564 : upsilonUpperTerm 100000000 1564 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1565 : upsilonUpperTerm 100000000 1565 = 150961539 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1566 : upsilonUpperTerm 100000000 1566 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1567 : upsilonUpperTerm 100000000 1567 = 100127714 := by
      rw [upsilonUpperTerm_of_factors _ _ [1567] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1568 : upsilonUpperTerm 100000000 1568 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1536 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1536 1 = 111263737 := upsilonUpperBlock_step b0 h1537
    have b2 : upsilonUpperBlock 100000000 1536 2 = 111263737 := upsilonUpperBlock_step b1 h1538
    have b3 : upsilonUpperBlock 100000000 1536 3 = 111263737 := upsilonUpperBlock_step b2 h1539
    have b4 : upsilonUpperBlock 100000000 1536 4 = 111263737 := upsilonUpperBlock_step b3 h1540
    have b5 : upsilonUpperBlock 100000000 1536 5 = 223660432 := upsilonUpperBlock_step b4 h1541
    have b6 : upsilonUpperBlock 100000000 1536 6 = 223660432 := upsilonUpperBlock_step b5 h1542
    have b7 : upsilonUpperBlock 100000000 1536 7 = 323790134 := upsilonUpperBlock_step b6 h1543
    have b8 : upsilonUpperBlock 100000000 1536 8 = 323790134 := upsilonUpperBlock_step b7 h1544
    have b9 : upsilonUpperBlock 100000000 1536 9 = 629672487 := upsilonUpperBlock_step b8 h1545
    have b10 : upsilonUpperBlock 100000000 1536 10 = 629672487 := upsilonUpperBlock_step b9 h1546
    have b11 : upsilonUpperBlock 100000000 1536 11 = 804672488 := upsilonUpperBlock_step b10 h1547
    have b12 : upsilonUpperBlock 100000000 1536 12 = 804672488 := upsilonUpperBlock_step b11 h1548
    have b13 : upsilonUpperBlock 100000000 1536 13 = 904801687 := upsilonUpperBlock_step b12 h1549
    have b14 : upsilonUpperBlock 100000000 1536 14 = 904801687 := upsilonUpperBlock_step b13 h1550
    have b15 : upsilonUpperBlock 100000000 1536 15 = 1155236470 := upsilonUpperBlock_step b14 h1551
    have b16 : upsilonUpperBlock 100000000 1536 16 = 1155236470 := upsilonUpperBlock_step b15 h1552
    have b17 : upsilonUpperBlock 100000000 1536 17 = 1255365336 := upsilonUpperBlock_step b16 h1553
    have b18 : upsilonUpperBlock 100000000 1536 18 = 1255365336 := upsilonUpperBlock_step b17 h1554
    have b19 : upsilonUpperBlock 100000000 1536 19 = 1406333078 := upsilonUpperBlock_step b18 h1555
    have b20 : upsilonUpperBlock 100000000 1536 20 = 1406333078 := upsilonUpperBlock_step b19 h1556
    have b21 : upsilonUpperBlock 100000000 1536 21 = 1406333078 := upsilonUpperBlock_step b20 h1557
    have b22 : upsilonUpperBlock 100000000 1536 22 = 1406333078 := upsilonUpperBlock_step b21 h1558
    have b23 : upsilonUpperBlock 100000000 1536 23 = 1506461448 := upsilonUpperBlock_step b22 h1559
    have b24 : upsilonUpperBlock 100000000 1536 24 = 1506461448 := upsilonUpperBlock_step b23 h1560
    have b25 : upsilonUpperBlock 100000000 1536 25 = 1640995983 := upsilonUpperBlock_step b24 h1561
    have b26 : upsilonUpperBlock 100000000 1536 26 = 1640995983 := upsilonUpperBlock_step b25 h1562
    have b27 : upsilonUpperBlock 100000000 1536 27 = 1841765214 := upsilonUpperBlock_step b26 h1563
    have b28 : upsilonUpperBlock 100000000 1536 28 = 1841765214 := upsilonUpperBlock_step b27 h1564
    have b29 : upsilonUpperBlock 100000000 1536 29 = 1992726753 := upsilonUpperBlock_step b28 h1565
    have b30 : upsilonUpperBlock 100000000 1536 30 = 1992726753 := upsilonUpperBlock_step b29 h1566
    have b31 : upsilonUpperBlock 100000000 1536 31 = 2092854467 := upsilonUpperBlock_step b30 h1567
    have b32 : upsilonUpperBlock 100000000 1536 32 = 2092854467 := upsilonUpperBlock_step b31 h1568
    exact b32
  ·
    have h1569 : upsilonUpperTerm 100000000 1569 = 200766284 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1570 : upsilonUpperTerm 100000000 1570 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1571 : upsilonUpperTerm 100000000 1571 = 100127389 := by
      rw [upsilonUpperTerm_of_factors _ _ [1571] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1572 : upsilonUpperTerm 100000000 1572 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1573 : upsilonUpperTerm 100000000 1573 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1574 : upsilonUpperTerm 100000000 1574 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1575 : upsilonUpperTerm 100000000 1575 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1576 : upsilonUpperTerm 100000000 1576 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1577 : upsilonUpperTerm 100000000 1577 = 113821139 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1578 : upsilonUpperTerm 100000000 1578 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1579 : upsilonUpperTerm 100000000 1579 = 100126743 := by
      rw [upsilonUpperTerm_of_factors _ _ [1579] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1580 : upsilonUpperTerm 100000000 1580 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1581 : upsilonUpperTerm 100000000 1581 = 240000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1582 : upsilonUpperTerm 100000000 1582 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1583 : upsilonUpperTerm 100000000 1583 = 100126423 := by
      rw [upsilonUpperTerm_of_factors _ _ [1583] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1584 : upsilonUpperTerm 100000000 1584 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1585 : upsilonUpperTerm 100000000 1585 = 150949368 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1586 : upsilonUpperTerm 100000000 1586 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1587 : upsilonUpperTerm 100000000 1587 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1588 : upsilonUpperTerm 100000000 1588 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1589 : upsilonUpperTerm 100000000 1589 = 134513275 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1590 : upsilonUpperTerm 100000000 1590 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1591 : upsilonUpperTerm 100000000 1591 = 110582011 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1592 : upsilonUpperTerm 100000000 1592 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1593 : upsilonUpperTerm 100000000 1593 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1594 : upsilonUpperTerm 100000000 1594 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1595 : upsilonUpperTerm 100000000 1595 = 192857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1596 : upsilonUpperTerm 100000000 1596 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1597 : upsilonUpperTerm 100000000 1597 = 100125314 := by
      rw [upsilonUpperTerm_of_factors _ _ [1597] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1598 : upsilonUpperTerm 100000000 1598 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h1599 : upsilonUpperTerm 100000000 1599 = 245000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h1600 : upsilonUpperTerm 100000000 1600 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 1568 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 1568 1 = 200766284 := upsilonUpperBlock_step b0 h1569
    have b2 : upsilonUpperBlock 100000000 1568 2 = 200766284 := upsilonUpperBlock_step b1 h1570
    have b3 : upsilonUpperBlock 100000000 1568 3 = 300893673 := upsilonUpperBlock_step b2 h1571
    have b4 : upsilonUpperBlock 100000000 1568 4 = 300893673 := upsilonUpperBlock_step b3 h1572
    have b5 : upsilonUpperBlock 100000000 1568 5 = 300893673 := upsilonUpperBlock_step b4 h1573
    have b6 : upsilonUpperBlock 100000000 1568 6 = 300893673 := upsilonUpperBlock_step b5 h1574
    have b7 : upsilonUpperBlock 100000000 1568 7 = 300893673 := upsilonUpperBlock_step b6 h1575
    have b8 : upsilonUpperBlock 100000000 1568 8 = 300893673 := upsilonUpperBlock_step b7 h1576
    have b9 : upsilonUpperBlock 100000000 1568 9 = 414714812 := upsilonUpperBlock_step b8 h1577
    have b10 : upsilonUpperBlock 100000000 1568 10 = 414714812 := upsilonUpperBlock_step b9 h1578
    have b11 : upsilonUpperBlock 100000000 1568 11 = 514841555 := upsilonUpperBlock_step b10 h1579
    have b12 : upsilonUpperBlock 100000000 1568 12 = 514841555 := upsilonUpperBlock_step b11 h1580
    have b13 : upsilonUpperBlock 100000000 1568 13 = 754841556 := upsilonUpperBlock_step b12 h1581
    have b14 : upsilonUpperBlock 100000000 1568 14 = 754841556 := upsilonUpperBlock_step b13 h1582
    have b15 : upsilonUpperBlock 100000000 1568 15 = 854967979 := upsilonUpperBlock_step b14 h1583
    have b16 : upsilonUpperBlock 100000000 1568 16 = 854967979 := upsilonUpperBlock_step b15 h1584
    have b17 : upsilonUpperBlock 100000000 1568 17 = 1005917347 := upsilonUpperBlock_step b16 h1585
    have b18 : upsilonUpperBlock 100000000 1568 18 = 1005917347 := upsilonUpperBlock_step b17 h1586
    have b19 : upsilonUpperBlock 100000000 1568 19 = 1005917347 := upsilonUpperBlock_step b18 h1587
    have b20 : upsilonUpperBlock 100000000 1568 20 = 1005917347 := upsilonUpperBlock_step b19 h1588
    have b21 : upsilonUpperBlock 100000000 1568 21 = 1140430622 := upsilonUpperBlock_step b20 h1589
    have b22 : upsilonUpperBlock 100000000 1568 22 = 1140430622 := upsilonUpperBlock_step b21 h1590
    have b23 : upsilonUpperBlock 100000000 1568 23 = 1251012633 := upsilonUpperBlock_step b22 h1591
    have b24 : upsilonUpperBlock 100000000 1568 24 = 1251012633 := upsilonUpperBlock_step b23 h1592
    have b25 : upsilonUpperBlock 100000000 1568 25 = 1251012633 := upsilonUpperBlock_step b24 h1593
    have b26 : upsilonUpperBlock 100000000 1568 26 = 1251012633 := upsilonUpperBlock_step b25 h1594
    have b27 : upsilonUpperBlock 100000000 1568 27 = 1443869776 := upsilonUpperBlock_step b26 h1595
    have b28 : upsilonUpperBlock 100000000 1568 28 = 1443869776 := upsilonUpperBlock_step b27 h1596
    have b29 : upsilonUpperBlock 100000000 1568 29 = 1543995090 := upsilonUpperBlock_step b28 h1597
    have b30 : upsilonUpperBlock 100000000 1568 30 = 1543995090 := upsilonUpperBlock_step b29 h1598
    have b31 : upsilonUpperBlock 100000000 1568 31 = 1788995091 := upsilonUpperBlock_step b30 h1599
    have b32 : upsilonUpperBlock 100000000 1568 32 = 1788995091 := upsilonUpperBlock_step b31 h1600
    exact b32

end Subcubic.UpsilonFinite
