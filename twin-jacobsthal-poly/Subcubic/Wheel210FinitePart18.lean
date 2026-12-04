import Subcubic.Wheel210FinitePart17

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_18 :
    wheelScaledBlock 100000000 2496 64 = 614039 ∧
    wheelScaledBlock 100000000 2560 64 = 602437 ∧
    wheelScaledBlock 100000000 2624 64 = 541644 ∧
    wheelScaledBlock 100000000 2688 6 = 74349 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h2497 : wheelScaledTerm 100000000 2497 = 44247 := by
      rw [wheelScaledTerm_of_factors _ _ [11,227] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2498 : wheelScaledTerm 100000000 2498 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2499 : wheelScaledTerm 100000000 2499 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2500 : wheelScaledTerm 100000000 2500 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2501 : wheelScaledTerm 100000000 2501 = 41666 := by
      rw [wheelScaledTerm_of_factors _ _ [41,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2502 : wheelScaledTerm 100000000 2502 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2503 : wheelScaledTerm 100000000 2503 = 39968 := by
      rw [wheelScaledTerm_of_factors _ _ [2503] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2504 : wheelScaledTerm 100000000 2504 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2505 : wheelScaledTerm 100000000 2505 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2506 : wheelScaledTerm 100000000 2506 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2507 : wheelScaledTerm 100000000 2507 = 42087 := by
      rw [wheelScaledTerm_of_factors _ _ [23,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2508 : wheelScaledTerm 100000000 2508 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2509 : wheelScaledTerm 100000000 2509 = 43402 := by
      rw [wheelScaledTerm_of_factors _ _ [13,193] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2510 : wheelScaledTerm 100000000 2510 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2511 : wheelScaledTerm 100000000 2511 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2512 : wheelScaledTerm 100000000 2512 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2513 : wheelScaledTerm 100000000 2513 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2514 : wheelScaledTerm 100000000 2514 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2515 : wheelScaledTerm 100000000 2515 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2516 : wheelScaledTerm 100000000 2516 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2517 : wheelScaledTerm 100000000 2517 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2518 : wheelScaledTerm 100000000 2518 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2519 : wheelScaledTerm 100000000 2519 = 43859 := by
      rw [wheelScaledTerm_of_factors _ _ [11,229] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2520 : wheelScaledTerm 100000000 2520 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2521 : wheelScaledTerm 100000000 2521 = 39682 := by
      rw [wheelScaledTerm_of_factors _ _ [2521] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2522 : wheelScaledTerm 100000000 2522 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2523 : wheelScaledTerm 100000000 2523 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2524 : wheelScaledTerm 100000000 2524 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2525 : wheelScaledTerm 100000000 2525 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2526 : wheelScaledTerm 100000000 2526 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2527 : wheelScaledTerm 100000000 2527 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2528 : wheelScaledTerm 100000000 2528 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2529 : wheelScaledTerm 100000000 2529 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2530 : wheelScaledTerm 100000000 2530 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2531 : wheelScaledTerm 100000000 2531 = 39525 := by
      rw [wheelScaledTerm_of_factors _ _ [2531] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2532 : wheelScaledTerm 100000000 2532 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2533 : wheelScaledTerm 100000000 2533 = 42229 := by
      rw [wheelScaledTerm_of_factors _ _ [17,149] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2534 : wheelScaledTerm 100000000 2534 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2535 : wheelScaledTerm 100000000 2535 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2536 : wheelScaledTerm 100000000 2536 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2537 : wheelScaledTerm 100000000 2537 = 41050 := by
      rw [wheelScaledTerm_of_factors _ _ [43,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2538 : wheelScaledTerm 100000000 2538 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2539 : wheelScaledTerm 100000000 2539 = 39401 := by
      rw [wheelScaledTerm_of_factors _ _ [2539] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2540 : wheelScaledTerm 100000000 2540 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2541 : wheelScaledTerm 100000000 2541 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2542 : wheelScaledTerm 100000000 2542 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2543 : wheelScaledTerm 100000000 2543 = 39339 := by
      rw [wheelScaledTerm_of_factors _ _ [2543] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2544 : wheelScaledTerm 100000000 2544 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2545 : wheelScaledTerm 100000000 2545 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2546 : wheelScaledTerm 100000000 2546 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2547 : wheelScaledTerm 100000000 2547 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2548 : wheelScaledTerm 100000000 2548 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2549 : wheelScaledTerm 100000000 2549 = 39246 := by
      rw [wheelScaledTerm_of_factors _ _ [2549] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2550 : wheelScaledTerm 100000000 2550 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2551 : wheelScaledTerm 100000000 2551 = 39215 := by
      rw [wheelScaledTerm_of_factors _ _ [2551] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2552 : wheelScaledTerm 100000000 2552 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2553 : wheelScaledTerm 100000000 2553 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2554 : wheelScaledTerm 100000000 2554 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2555 : wheelScaledTerm 100000000 2555 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2556 : wheelScaledTerm 100000000 2556 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2557 : wheelScaledTerm 100000000 2557 = 39123 := by
      rw [wheelScaledTerm_of_factors _ _ [2557] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2558 : wheelScaledTerm 100000000 2558 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2559 : wheelScaledTerm 100000000 2559 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2560 : wheelScaledTerm 100000000 2560 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2496 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2496 1 = 44247 := wheelScaledBlock_step b0 h2497
    have b2 : wheelScaledBlock 100000000 2496 2 = 44247 := wheelScaledBlock_step b1 h2498
    have b3 : wheelScaledBlock 100000000 2496 3 = 44247 := wheelScaledBlock_step b2 h2499
    have b4 : wheelScaledBlock 100000000 2496 4 = 44247 := wheelScaledBlock_step b3 h2500
    have b5 : wheelScaledBlock 100000000 2496 5 = 85913 := wheelScaledBlock_step b4 h2501
    have b6 : wheelScaledBlock 100000000 2496 6 = 85913 := wheelScaledBlock_step b5 h2502
    have b7 : wheelScaledBlock 100000000 2496 7 = 125881 := wheelScaledBlock_step b6 h2503
    have b8 : wheelScaledBlock 100000000 2496 8 = 125881 := wheelScaledBlock_step b7 h2504
    have b9 : wheelScaledBlock 100000000 2496 9 = 125881 := wheelScaledBlock_step b8 h2505
    have b10 : wheelScaledBlock 100000000 2496 10 = 125881 := wheelScaledBlock_step b9 h2506
    have b11 : wheelScaledBlock 100000000 2496 11 = 167968 := wheelScaledBlock_step b10 h2507
    have b12 : wheelScaledBlock 100000000 2496 12 = 167968 := wheelScaledBlock_step b11 h2508
    have b13 : wheelScaledBlock 100000000 2496 13 = 211370 := wheelScaledBlock_step b12 h2509
    have b14 : wheelScaledBlock 100000000 2496 14 = 211370 := wheelScaledBlock_step b13 h2510
    have b15 : wheelScaledBlock 100000000 2496 15 = 211370 := wheelScaledBlock_step b14 h2511
    have b16 : wheelScaledBlock 100000000 2496 16 = 211370 := wheelScaledBlock_step b15 h2512
    have b17 : wheelScaledBlock 100000000 2496 17 = 211370 := wheelScaledBlock_step b16 h2513
    have b18 : wheelScaledBlock 100000000 2496 18 = 211370 := wheelScaledBlock_step b17 h2514
    have b19 : wheelScaledBlock 100000000 2496 19 = 211370 := wheelScaledBlock_step b18 h2515
    have b20 : wheelScaledBlock 100000000 2496 20 = 211370 := wheelScaledBlock_step b19 h2516
    have b21 : wheelScaledBlock 100000000 2496 21 = 211370 := wheelScaledBlock_step b20 h2517
    have b22 : wheelScaledBlock 100000000 2496 22 = 211370 := wheelScaledBlock_step b21 h2518
    have b23 : wheelScaledBlock 100000000 2496 23 = 255229 := wheelScaledBlock_step b22 h2519
    have b24 : wheelScaledBlock 100000000 2496 24 = 255229 := wheelScaledBlock_step b23 h2520
    have b25 : wheelScaledBlock 100000000 2496 25 = 294911 := wheelScaledBlock_step b24 h2521
    have b26 : wheelScaledBlock 100000000 2496 26 = 294911 := wheelScaledBlock_step b25 h2522
    have b27 : wheelScaledBlock 100000000 2496 27 = 294911 := wheelScaledBlock_step b26 h2523
    have b28 : wheelScaledBlock 100000000 2496 28 = 294911 := wheelScaledBlock_step b27 h2524
    have b29 : wheelScaledBlock 100000000 2496 29 = 294911 := wheelScaledBlock_step b28 h2525
    have b30 : wheelScaledBlock 100000000 2496 30 = 294911 := wheelScaledBlock_step b29 h2526
    have b31 : wheelScaledBlock 100000000 2496 31 = 294911 := wheelScaledBlock_step b30 h2527
    have b32 : wheelScaledBlock 100000000 2496 32 = 294911 := wheelScaledBlock_step b31 h2528
    have b33 : wheelScaledBlock 100000000 2496 33 = 294911 := wheelScaledBlock_step b32 h2529
    have b34 : wheelScaledBlock 100000000 2496 34 = 294911 := wheelScaledBlock_step b33 h2530
    have b35 : wheelScaledBlock 100000000 2496 35 = 334436 := wheelScaledBlock_step b34 h2531
    have b36 : wheelScaledBlock 100000000 2496 36 = 334436 := wheelScaledBlock_step b35 h2532
    have b37 : wheelScaledBlock 100000000 2496 37 = 376665 := wheelScaledBlock_step b36 h2533
    have b38 : wheelScaledBlock 100000000 2496 38 = 376665 := wheelScaledBlock_step b37 h2534
    have b39 : wheelScaledBlock 100000000 2496 39 = 376665 := wheelScaledBlock_step b38 h2535
    have b40 : wheelScaledBlock 100000000 2496 40 = 376665 := wheelScaledBlock_step b39 h2536
    have b41 : wheelScaledBlock 100000000 2496 41 = 417715 := wheelScaledBlock_step b40 h2537
    have b42 : wheelScaledBlock 100000000 2496 42 = 417715 := wheelScaledBlock_step b41 h2538
    have b43 : wheelScaledBlock 100000000 2496 43 = 457116 := wheelScaledBlock_step b42 h2539
    have b44 : wheelScaledBlock 100000000 2496 44 = 457116 := wheelScaledBlock_step b43 h2540
    have b45 : wheelScaledBlock 100000000 2496 45 = 457116 := wheelScaledBlock_step b44 h2541
    have b46 : wheelScaledBlock 100000000 2496 46 = 457116 := wheelScaledBlock_step b45 h2542
    have b47 : wheelScaledBlock 100000000 2496 47 = 496455 := wheelScaledBlock_step b46 h2543
    have b48 : wheelScaledBlock 100000000 2496 48 = 496455 := wheelScaledBlock_step b47 h2544
    have b49 : wheelScaledBlock 100000000 2496 49 = 496455 := wheelScaledBlock_step b48 h2545
    have b50 : wheelScaledBlock 100000000 2496 50 = 496455 := wheelScaledBlock_step b49 h2546
    have b51 : wheelScaledBlock 100000000 2496 51 = 496455 := wheelScaledBlock_step b50 h2547
    have b52 : wheelScaledBlock 100000000 2496 52 = 496455 := wheelScaledBlock_step b51 h2548
    have b53 : wheelScaledBlock 100000000 2496 53 = 535701 := wheelScaledBlock_step b52 h2549
    have b54 : wheelScaledBlock 100000000 2496 54 = 535701 := wheelScaledBlock_step b53 h2550
    have b55 : wheelScaledBlock 100000000 2496 55 = 574916 := wheelScaledBlock_step b54 h2551
    have b56 : wheelScaledBlock 100000000 2496 56 = 574916 := wheelScaledBlock_step b55 h2552
    have b57 : wheelScaledBlock 100000000 2496 57 = 574916 := wheelScaledBlock_step b56 h2553
    have b58 : wheelScaledBlock 100000000 2496 58 = 574916 := wheelScaledBlock_step b57 h2554
    have b59 : wheelScaledBlock 100000000 2496 59 = 574916 := wheelScaledBlock_step b58 h2555
    have b60 : wheelScaledBlock 100000000 2496 60 = 574916 := wheelScaledBlock_step b59 h2556
    have b61 : wheelScaledBlock 100000000 2496 61 = 614039 := wheelScaledBlock_step b60 h2557
    have b62 : wheelScaledBlock 100000000 2496 62 = 614039 := wheelScaledBlock_step b61 h2558
    have b63 : wheelScaledBlock 100000000 2496 63 = 614039 := wheelScaledBlock_step b62 h2559
    have b64 : wheelScaledBlock 100000000 2496 64 = 614039 := wheelScaledBlock_step b63 h2560
    exact b64
  ·
    have h2561 : wheelScaledTerm 100000000 2561 = 42517 := by
      rw [wheelScaledTerm_of_factors _ _ [13,197] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2562 : wheelScaledTerm 100000000 2562 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2563 : wheelScaledTerm 100000000 2563 = 43103 := by
      rw [wheelScaledTerm_of_factors _ _ [11,233] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2564 : wheelScaledTerm 100000000 2564 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2565 : wheelScaledTerm 100000000 2565 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2566 : wheelScaledTerm 100000000 2566 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2567 : wheelScaledTerm 100000000 2567 = 41666 := by
      rw [wheelScaledTerm_of_factors _ _ [17,151] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2568 : wheelScaledTerm 100000000 2568 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2569 : wheelScaledTerm 100000000 2569 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2570 : wheelScaledTerm 100000000 2570 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2571 : wheelScaledTerm 100000000 2571 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2572 : wheelScaledTerm 100000000 2572 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2573 : wheelScaledTerm 100000000 2573 = 40650 := by
      rw [wheelScaledTerm_of_factors _ _ [31,83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2574 : wheelScaledTerm 100000000 2574 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2575 : wheelScaledTerm 100000000 2575 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2576 : wheelScaledTerm 100000000 2576 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2577 : wheelScaledTerm 100000000 2577 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2578 : wheelScaledTerm 100000000 2578 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2579 : wheelScaledTerm 100000000 2579 = 38789 := by
      rw [wheelScaledTerm_of_factors _ _ [2579] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2580 : wheelScaledTerm 100000000 2580 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2581 : wheelScaledTerm 100000000 2581 = 40584 := by
      rw [wheelScaledTerm_of_factors _ _ [29,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2582 : wheelScaledTerm 100000000 2582 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2583 : wheelScaledTerm 100000000 2583 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2584 : wheelScaledTerm 100000000 2584 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2585 : wheelScaledTerm 100000000 2585 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2586 : wheelScaledTerm 100000000 2586 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2587 : wheelScaledTerm 100000000 2587 = 42087 := by
      rw [wheelScaledTerm_of_factors _ _ [13,199] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2588 : wheelScaledTerm 100000000 2588 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2589 : wheelScaledTerm 100000000 2589 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2590 : wheelScaledTerm 100000000 2590 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2591 : wheelScaledTerm 100000000 2591 = 38610 := by
      rw [wheelScaledTerm_of_factors _ _ [2591] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2592 : wheelScaledTerm 100000000 2592 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2593 : wheelScaledTerm 100000000 2593 = 38580 := by
      rw [wheelScaledTerm_of_factors _ _ [2593] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2594 : wheelScaledTerm 100000000 2594 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2595 : wheelScaledTerm 100000000 2595 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2596 : wheelScaledTerm 100000000 2596 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2597 : wheelScaledTerm 100000000 2597 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2598 : wheelScaledTerm 100000000 2598 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2599 : wheelScaledTerm 100000000 2599 = 40584 := by
      rw [wheelScaledTerm_of_factors _ _ [23,113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2600 : wheelScaledTerm 100000000 2600 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2601 : wheelScaledTerm 100000000 2601 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2602 : wheelScaledTerm 100000000 2602 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2603 : wheelScaledTerm 100000000 2603 = 40849 := by
      rw [wheelScaledTerm_of_factors _ _ [19,137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2604 : wheelScaledTerm 100000000 2604 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2605 : wheelScaledTerm 100000000 2605 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2606 : wheelScaledTerm 100000000 2606 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2607 : wheelScaledTerm 100000000 2607 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2608 : wheelScaledTerm 100000000 2608 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2609 : wheelScaledTerm 100000000 2609 = 38343 := by
      rw [wheelScaledTerm_of_factors _ _ [2609] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2610 : wheelScaledTerm 100000000 2610 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2611 : wheelScaledTerm 100000000 2611 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2612 : wheelScaledTerm 100000000 2612 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2613 : wheelScaledTerm 100000000 2613 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2614 : wheelScaledTerm 100000000 2614 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2615 : wheelScaledTerm 100000000 2615 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2616 : wheelScaledTerm 100000000 2616 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2617 : wheelScaledTerm 100000000 2617 = 38226 := by
      rw [wheelScaledTerm_of_factors _ _ [2617] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2618 : wheelScaledTerm 100000000 2618 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2619 : wheelScaledTerm 100000000 2619 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2620 : wheelScaledTerm 100000000 2620 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2621 : wheelScaledTerm 100000000 2621 = 38167 := by
      rw [wheelScaledTerm_of_factors _ _ [2621] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2622 : wheelScaledTerm 100000000 2622 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2623 : wheelScaledTerm 100000000 2623 = 39682 := by
      rw [wheelScaledTerm_of_factors _ _ [43,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2624 : wheelScaledTerm 100000000 2624 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2560 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2560 1 = 42517 := wheelScaledBlock_step b0 h2561
    have b2 : wheelScaledBlock 100000000 2560 2 = 42517 := wheelScaledBlock_step b1 h2562
    have b3 : wheelScaledBlock 100000000 2560 3 = 85620 := wheelScaledBlock_step b2 h2563
    have b4 : wheelScaledBlock 100000000 2560 4 = 85620 := wheelScaledBlock_step b3 h2564
    have b5 : wheelScaledBlock 100000000 2560 5 = 85620 := wheelScaledBlock_step b4 h2565
    have b6 : wheelScaledBlock 100000000 2560 6 = 85620 := wheelScaledBlock_step b5 h2566
    have b7 : wheelScaledBlock 100000000 2560 7 = 127286 := wheelScaledBlock_step b6 h2567
    have b8 : wheelScaledBlock 100000000 2560 8 = 127286 := wheelScaledBlock_step b7 h2568
    have b9 : wheelScaledBlock 100000000 2560 9 = 127286 := wheelScaledBlock_step b8 h2569
    have b10 : wheelScaledBlock 100000000 2560 10 = 127286 := wheelScaledBlock_step b9 h2570
    have b11 : wheelScaledBlock 100000000 2560 11 = 127286 := wheelScaledBlock_step b10 h2571
    have b12 : wheelScaledBlock 100000000 2560 12 = 127286 := wheelScaledBlock_step b11 h2572
    have b13 : wheelScaledBlock 100000000 2560 13 = 167936 := wheelScaledBlock_step b12 h2573
    have b14 : wheelScaledBlock 100000000 2560 14 = 167936 := wheelScaledBlock_step b13 h2574
    have b15 : wheelScaledBlock 100000000 2560 15 = 167936 := wheelScaledBlock_step b14 h2575
    have b16 : wheelScaledBlock 100000000 2560 16 = 167936 := wheelScaledBlock_step b15 h2576
    have b17 : wheelScaledBlock 100000000 2560 17 = 167936 := wheelScaledBlock_step b16 h2577
    have b18 : wheelScaledBlock 100000000 2560 18 = 167936 := wheelScaledBlock_step b17 h2578
    have b19 : wheelScaledBlock 100000000 2560 19 = 206725 := wheelScaledBlock_step b18 h2579
    have b20 : wheelScaledBlock 100000000 2560 20 = 206725 := wheelScaledBlock_step b19 h2580
    have b21 : wheelScaledBlock 100000000 2560 21 = 247309 := wheelScaledBlock_step b20 h2581
    have b22 : wheelScaledBlock 100000000 2560 22 = 247309 := wheelScaledBlock_step b21 h2582
    have b23 : wheelScaledBlock 100000000 2560 23 = 247309 := wheelScaledBlock_step b22 h2583
    have b24 : wheelScaledBlock 100000000 2560 24 = 247309 := wheelScaledBlock_step b23 h2584
    have b25 : wheelScaledBlock 100000000 2560 25 = 247309 := wheelScaledBlock_step b24 h2585
    have b26 : wheelScaledBlock 100000000 2560 26 = 247309 := wheelScaledBlock_step b25 h2586
    have b27 : wheelScaledBlock 100000000 2560 27 = 289396 := wheelScaledBlock_step b26 h2587
    have b28 : wheelScaledBlock 100000000 2560 28 = 289396 := wheelScaledBlock_step b27 h2588
    have b29 : wheelScaledBlock 100000000 2560 29 = 289396 := wheelScaledBlock_step b28 h2589
    have b30 : wheelScaledBlock 100000000 2560 30 = 289396 := wheelScaledBlock_step b29 h2590
    have b31 : wheelScaledBlock 100000000 2560 31 = 328006 := wheelScaledBlock_step b30 h2591
    have b32 : wheelScaledBlock 100000000 2560 32 = 328006 := wheelScaledBlock_step b31 h2592
    have b33 : wheelScaledBlock 100000000 2560 33 = 366586 := wheelScaledBlock_step b32 h2593
    have b34 : wheelScaledBlock 100000000 2560 34 = 366586 := wheelScaledBlock_step b33 h2594
    have b35 : wheelScaledBlock 100000000 2560 35 = 366586 := wheelScaledBlock_step b34 h2595
    have b36 : wheelScaledBlock 100000000 2560 36 = 366586 := wheelScaledBlock_step b35 h2596
    have b37 : wheelScaledBlock 100000000 2560 37 = 366586 := wheelScaledBlock_step b36 h2597
    have b38 : wheelScaledBlock 100000000 2560 38 = 366586 := wheelScaledBlock_step b37 h2598
    have b39 : wheelScaledBlock 100000000 2560 39 = 407170 := wheelScaledBlock_step b38 h2599
    have b40 : wheelScaledBlock 100000000 2560 40 = 407170 := wheelScaledBlock_step b39 h2600
    have b41 : wheelScaledBlock 100000000 2560 41 = 407170 := wheelScaledBlock_step b40 h2601
    have b42 : wheelScaledBlock 100000000 2560 42 = 407170 := wheelScaledBlock_step b41 h2602
    have b43 : wheelScaledBlock 100000000 2560 43 = 448019 := wheelScaledBlock_step b42 h2603
    have b44 : wheelScaledBlock 100000000 2560 44 = 448019 := wheelScaledBlock_step b43 h2604
    have b45 : wheelScaledBlock 100000000 2560 45 = 448019 := wheelScaledBlock_step b44 h2605
    have b46 : wheelScaledBlock 100000000 2560 46 = 448019 := wheelScaledBlock_step b45 h2606
    have b47 : wheelScaledBlock 100000000 2560 47 = 448019 := wheelScaledBlock_step b46 h2607
    have b48 : wheelScaledBlock 100000000 2560 48 = 448019 := wheelScaledBlock_step b47 h2608
    have b49 : wheelScaledBlock 100000000 2560 49 = 486362 := wheelScaledBlock_step b48 h2609
    have b50 : wheelScaledBlock 100000000 2560 50 = 486362 := wheelScaledBlock_step b49 h2610
    have b51 : wheelScaledBlock 100000000 2560 51 = 486362 := wheelScaledBlock_step b50 h2611
    have b52 : wheelScaledBlock 100000000 2560 52 = 486362 := wheelScaledBlock_step b51 h2612
    have b53 : wheelScaledBlock 100000000 2560 53 = 486362 := wheelScaledBlock_step b52 h2613
    have b54 : wheelScaledBlock 100000000 2560 54 = 486362 := wheelScaledBlock_step b53 h2614
    have b55 : wheelScaledBlock 100000000 2560 55 = 486362 := wheelScaledBlock_step b54 h2615
    have b56 : wheelScaledBlock 100000000 2560 56 = 486362 := wheelScaledBlock_step b55 h2616
    have b57 : wheelScaledBlock 100000000 2560 57 = 524588 := wheelScaledBlock_step b56 h2617
    have b58 : wheelScaledBlock 100000000 2560 58 = 524588 := wheelScaledBlock_step b57 h2618
    have b59 : wheelScaledBlock 100000000 2560 59 = 524588 := wheelScaledBlock_step b58 h2619
    have b60 : wheelScaledBlock 100000000 2560 60 = 524588 := wheelScaledBlock_step b59 h2620
    have b61 : wheelScaledBlock 100000000 2560 61 = 562755 := wheelScaledBlock_step b60 h2621
    have b62 : wheelScaledBlock 100000000 2560 62 = 562755 := wheelScaledBlock_step b61 h2622
    have b63 : wheelScaledBlock 100000000 2560 63 = 602437 := wheelScaledBlock_step b62 h2623
    have b64 : wheelScaledBlock 100000000 2560 64 = 602437 := wheelScaledBlock_step b63 h2624
    exact b64
  ·
    have h2625 : wheelScaledTerm 100000000 2625 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2626 : wheelScaledTerm 100000000 2626 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2627 : wheelScaledTerm 100000000 2627 = 39682 := by
      rw [wheelScaledTerm_of_factors _ _ [37,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2628 : wheelScaledTerm 100000000 2628 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2629 : wheelScaledTerm 100000000 2629 = 42016 := by
      rw [wheelScaledTerm_of_factors _ _ [11,239] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2630 : wheelScaledTerm 100000000 2630 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2631 : wheelScaledTerm 100000000 2631 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2632 : wheelScaledTerm 100000000 2632 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2633 : wheelScaledTerm 100000000 2633 = 37993 := by
      rw [wheelScaledTerm_of_factors _ _ [2633] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2634 : wheelScaledTerm 100000000 2634 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2635 : wheelScaledTerm 100000000 2635 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2636 : wheelScaledTerm 100000000 2636 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2637 : wheelScaledTerm 100000000 2637 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2638 : wheelScaledTerm 100000000 2638 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2639 : wheelScaledTerm 100000000 2639 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2640 : wheelScaledTerm 100000000 2640 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2641 : wheelScaledTerm 100000000 2641 = 40257 := by
      rw [wheelScaledTerm_of_factors _ _ [19,139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2642 : wheelScaledTerm 100000000 2642 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2643 : wheelScaledTerm 100000000 2643 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2644 : wheelScaledTerm 100000000 2644 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2645 : wheelScaledTerm 100000000 2645 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2646 : wheelScaledTerm 100000000 2646 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2647 : wheelScaledTerm 100000000 2647 = 37792 := by
      rw [wheelScaledTerm_of_factors _ _ [2647] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2648 : wheelScaledTerm 100000000 2648 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2649 : wheelScaledTerm 100000000 2649 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2650 : wheelScaledTerm 100000000 2650 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2651 : wheelScaledTerm 100000000 2651 = 41666 := by
      rw [wheelScaledTerm_of_factors _ _ [11,241] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2652 : wheelScaledTerm 100000000 2652 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2653 : wheelScaledTerm 100000000 2653 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2654 : wheelScaledTerm 100000000 2654 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2655 : wheelScaledTerm 100000000 2655 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2656 : wheelScaledTerm 100000000 2656 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2657 : wheelScaledTerm 100000000 2657 = 37650 := by
      rw [wheelScaledTerm_of_factors _ _ [2657] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2658 : wheelScaledTerm 100000000 2658 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2659 : wheelScaledTerm 100000000 2659 = 37622 := by
      rw [wheelScaledTerm_of_factors _ _ [2659] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2660 : wheelScaledTerm 100000000 2660 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2661 : wheelScaledTerm 100000000 2661 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2662 : wheelScaledTerm 100000000 2662 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2663 : wheelScaledTerm 100000000 2663 = 37565 := by
      rw [wheelScaledTerm_of_factors _ _ [2663] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2664 : wheelScaledTerm 100000000 2664 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2665 : wheelScaledTerm 100000000 2665 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2666 : wheelScaledTerm 100000000 2666 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2667 : wheelScaledTerm 100000000 2667 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2668 : wheelScaledTerm 100000000 2668 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2669 : wheelScaledTerm 100000000 2669 = 40064 := by
      rw [wheelScaledTerm_of_factors _ _ [17,157] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2670 : wheelScaledTerm 100000000 2670 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2671 : wheelScaledTerm 100000000 2671 = 37453 := by
      rw [wheelScaledTerm_of_factors _ _ [2671] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2672 : wheelScaledTerm 100000000 2672 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2673 : wheelScaledTerm 100000000 2673 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2674 : wheelScaledTerm 100000000 2674 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2675 : wheelScaledTerm 100000000 2675 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2676 : wheelScaledTerm 100000000 2676 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2677 : wheelScaledTerm 100000000 2677 = 37369 := by
      rw [wheelScaledTerm_of_factors _ _ [2677] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2678 : wheelScaledTerm 100000000 2678 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2679 : wheelScaledTerm 100000000 2679 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2680 : wheelScaledTerm 100000000 2680 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2681 : wheelScaledTerm 100000000 2681 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2682 : wheelScaledTerm 100000000 2682 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2683 : wheelScaledTerm 100000000 2683 = 37285 := by
      rw [wheelScaledTerm_of_factors _ _ [2683] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2684 : wheelScaledTerm 100000000 2684 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2685 : wheelScaledTerm 100000000 2685 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2686 : wheelScaledTerm 100000000 2686 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2687 : wheelScaledTerm 100000000 2687 = 37230 := by
      rw [wheelScaledTerm_of_factors _ _ [2687] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2688 : wheelScaledTerm 100000000 2688 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2624 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2624 1 = 0 := wheelScaledBlock_step b0 h2625
    have b2 : wheelScaledBlock 100000000 2624 2 = 0 := wheelScaledBlock_step b1 h2626
    have b3 : wheelScaledBlock 100000000 2624 3 = 39682 := wheelScaledBlock_step b2 h2627
    have b4 : wheelScaledBlock 100000000 2624 4 = 39682 := wheelScaledBlock_step b3 h2628
    have b5 : wheelScaledBlock 100000000 2624 5 = 81698 := wheelScaledBlock_step b4 h2629
    have b6 : wheelScaledBlock 100000000 2624 6 = 81698 := wheelScaledBlock_step b5 h2630
    have b7 : wheelScaledBlock 100000000 2624 7 = 81698 := wheelScaledBlock_step b6 h2631
    have b8 : wheelScaledBlock 100000000 2624 8 = 81698 := wheelScaledBlock_step b7 h2632
    have b9 : wheelScaledBlock 100000000 2624 9 = 119691 := wheelScaledBlock_step b8 h2633
    have b10 : wheelScaledBlock 100000000 2624 10 = 119691 := wheelScaledBlock_step b9 h2634
    have b11 : wheelScaledBlock 100000000 2624 11 = 119691 := wheelScaledBlock_step b10 h2635
    have b12 : wheelScaledBlock 100000000 2624 12 = 119691 := wheelScaledBlock_step b11 h2636
    have b13 : wheelScaledBlock 100000000 2624 13 = 119691 := wheelScaledBlock_step b12 h2637
    have b14 : wheelScaledBlock 100000000 2624 14 = 119691 := wheelScaledBlock_step b13 h2638
    have b15 : wheelScaledBlock 100000000 2624 15 = 119691 := wheelScaledBlock_step b14 h2639
    have b16 : wheelScaledBlock 100000000 2624 16 = 119691 := wheelScaledBlock_step b15 h2640
    have b17 : wheelScaledBlock 100000000 2624 17 = 159948 := wheelScaledBlock_step b16 h2641
    have b18 : wheelScaledBlock 100000000 2624 18 = 159948 := wheelScaledBlock_step b17 h2642
    have b19 : wheelScaledBlock 100000000 2624 19 = 159948 := wheelScaledBlock_step b18 h2643
    have b20 : wheelScaledBlock 100000000 2624 20 = 159948 := wheelScaledBlock_step b19 h2644
    have b21 : wheelScaledBlock 100000000 2624 21 = 159948 := wheelScaledBlock_step b20 h2645
    have b22 : wheelScaledBlock 100000000 2624 22 = 159948 := wheelScaledBlock_step b21 h2646
    have b23 : wheelScaledBlock 100000000 2624 23 = 197740 := wheelScaledBlock_step b22 h2647
    have b24 : wheelScaledBlock 100000000 2624 24 = 197740 := wheelScaledBlock_step b23 h2648
    have b25 : wheelScaledBlock 100000000 2624 25 = 197740 := wheelScaledBlock_step b24 h2649
    have b26 : wheelScaledBlock 100000000 2624 26 = 197740 := wheelScaledBlock_step b25 h2650
    have b27 : wheelScaledBlock 100000000 2624 27 = 239406 := wheelScaledBlock_step b26 h2651
    have b28 : wheelScaledBlock 100000000 2624 28 = 239406 := wheelScaledBlock_step b27 h2652
    have b29 : wheelScaledBlock 100000000 2624 29 = 239406 := wheelScaledBlock_step b28 h2653
    have b30 : wheelScaledBlock 100000000 2624 30 = 239406 := wheelScaledBlock_step b29 h2654
    have b31 : wheelScaledBlock 100000000 2624 31 = 239406 := wheelScaledBlock_step b30 h2655
    have b32 : wheelScaledBlock 100000000 2624 32 = 239406 := wheelScaledBlock_step b31 h2656
    have b33 : wheelScaledBlock 100000000 2624 33 = 277056 := wheelScaledBlock_step b32 h2657
    have b34 : wheelScaledBlock 100000000 2624 34 = 277056 := wheelScaledBlock_step b33 h2658
    have b35 : wheelScaledBlock 100000000 2624 35 = 314678 := wheelScaledBlock_step b34 h2659
    have b36 : wheelScaledBlock 100000000 2624 36 = 314678 := wheelScaledBlock_step b35 h2660
    have b37 : wheelScaledBlock 100000000 2624 37 = 314678 := wheelScaledBlock_step b36 h2661
    have b38 : wheelScaledBlock 100000000 2624 38 = 314678 := wheelScaledBlock_step b37 h2662
    have b39 : wheelScaledBlock 100000000 2624 39 = 352243 := wheelScaledBlock_step b38 h2663
    have b40 : wheelScaledBlock 100000000 2624 40 = 352243 := wheelScaledBlock_step b39 h2664
    have b41 : wheelScaledBlock 100000000 2624 41 = 352243 := wheelScaledBlock_step b40 h2665
    have b42 : wheelScaledBlock 100000000 2624 42 = 352243 := wheelScaledBlock_step b41 h2666
    have b43 : wheelScaledBlock 100000000 2624 43 = 352243 := wheelScaledBlock_step b42 h2667
    have b44 : wheelScaledBlock 100000000 2624 44 = 352243 := wheelScaledBlock_step b43 h2668
    have b45 : wheelScaledBlock 100000000 2624 45 = 392307 := wheelScaledBlock_step b44 h2669
    have b46 : wheelScaledBlock 100000000 2624 46 = 392307 := wheelScaledBlock_step b45 h2670
    have b47 : wheelScaledBlock 100000000 2624 47 = 429760 := wheelScaledBlock_step b46 h2671
    have b48 : wheelScaledBlock 100000000 2624 48 = 429760 := wheelScaledBlock_step b47 h2672
    have b49 : wheelScaledBlock 100000000 2624 49 = 429760 := wheelScaledBlock_step b48 h2673
    have b50 : wheelScaledBlock 100000000 2624 50 = 429760 := wheelScaledBlock_step b49 h2674
    have b51 : wheelScaledBlock 100000000 2624 51 = 429760 := wheelScaledBlock_step b50 h2675
    have b52 : wheelScaledBlock 100000000 2624 52 = 429760 := wheelScaledBlock_step b51 h2676
    have b53 : wheelScaledBlock 100000000 2624 53 = 467129 := wheelScaledBlock_step b52 h2677
    have b54 : wheelScaledBlock 100000000 2624 54 = 467129 := wheelScaledBlock_step b53 h2678
    have b55 : wheelScaledBlock 100000000 2624 55 = 467129 := wheelScaledBlock_step b54 h2679
    have b56 : wheelScaledBlock 100000000 2624 56 = 467129 := wheelScaledBlock_step b55 h2680
    have b57 : wheelScaledBlock 100000000 2624 57 = 467129 := wheelScaledBlock_step b56 h2681
    have b58 : wheelScaledBlock 100000000 2624 58 = 467129 := wheelScaledBlock_step b57 h2682
    have b59 : wheelScaledBlock 100000000 2624 59 = 504414 := wheelScaledBlock_step b58 h2683
    have b60 : wheelScaledBlock 100000000 2624 60 = 504414 := wheelScaledBlock_step b59 h2684
    have b61 : wheelScaledBlock 100000000 2624 61 = 504414 := wheelScaledBlock_step b60 h2685
    have b62 : wheelScaledBlock 100000000 2624 62 = 504414 := wheelScaledBlock_step b61 h2686
    have b63 : wheelScaledBlock 100000000 2624 63 = 541644 := wheelScaledBlock_step b62 h2687
    have b64 : wheelScaledBlock 100000000 2624 64 = 541644 := wheelScaledBlock_step b63 h2688
    exact b64
  ·
    have h2689 : wheelScaledTerm 100000000 2689 = 37202 := by
      rw [wheelScaledTerm_of_factors _ _ [2689] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2690 : wheelScaledTerm 100000000 2690 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2691 : wheelScaledTerm 100000000 2691 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2692 : wheelScaledTerm 100000000 2692 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h2693 : wheelScaledTerm 100000000 2693 = 37147 := by
      rw [wheelScaledTerm_of_factors _ _ [2693] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2694 : wheelScaledTerm 100000000 2694 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 2688 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 2688 1 = 37202 := wheelScaledBlock_step b0 h2689
    have b2 : wheelScaledBlock 100000000 2688 2 = 37202 := wheelScaledBlock_step b1 h2690
    have b3 : wheelScaledBlock 100000000 2688 3 = 37202 := wheelScaledBlock_step b2 h2691
    have b4 : wheelScaledBlock 100000000 2688 4 = 37202 := wheelScaledBlock_step b3 h2692
    have b5 : wheelScaledBlock 100000000 2688 5 = 74349 := wheelScaledBlock_step b4 h2693
    have b6 : wheelScaledBlock 100000000 2688 6 = 74349 := wheelScaledBlock_step b5 h2694
    exact b6

end Subcubic.Wheel210.Finite
