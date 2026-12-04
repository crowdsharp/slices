import Subcubic.SelbergPrefixPart13

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_15 :
    selbergScaledBlock 100000000 2528 32 = 548026 ∧
    selbergScaledBlock 100000000 2560 32 = 602580 ∧
    selbergScaledBlock 100000000 2592 32 = 615108 ∧
    selbergScaledBlock 100000000 2624 32 = 555767 ∧
    selbergScaledBlock 100000000 2656 32 = 651131 ∧
    selbergScaledBlock 100000000 2688 32 = 579166 ∧
    selbergScaledBlock 100000000 2720 32 = 595031 ∧
    selbergScaledBlock 100000000 2752 32 = 521549 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2529 : selbergScaledTerm 100000000 2529 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2530 : selbergScaledTerm 100000000 2530 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2531 : selbergScaledTerm 100000000 2531 = 39525 := by
      rw [selbergScaledTerm_of_factors _ _ [2531] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2532 : selbergScaledTerm 100000000 2532 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2533 : selbergScaledTerm 100000000 2533 = 42229 := by
      rw [selbergScaledTerm_of_factors _ _ [17,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2534 : selbergScaledTerm 100000000 2534 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2535 : selbergScaledTerm 100000000 2535 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2536 : selbergScaledTerm 100000000 2536 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2537 : selbergScaledTerm 100000000 2537 = 41050 := by
      rw [selbergScaledTerm_of_factors _ _ [43,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2538 : selbergScaledTerm 100000000 2538 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2539 : selbergScaledTerm 100000000 2539 = 39401 := by
      rw [selbergScaledTerm_of_factors _ _ [2539] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2540 : selbergScaledTerm 100000000 2540 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2541 : selbergScaledTerm 100000000 2541 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2542 : selbergScaledTerm 100000000 2542 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2543 : selbergScaledTerm 100000000 2543 = 39339 := by
      rw [selbergScaledTerm_of_factors _ _ [2543] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2544 : selbergScaledTerm 100000000 2544 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2545 : selbergScaledTerm 100000000 2545 = 49212 := by
      rw [selbergScaledTerm_of_factors _ _ [5,509] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2546 : selbergScaledTerm 100000000 2546 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2547 : selbergScaledTerm 100000000 2547 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2548 : selbergScaledTerm 100000000 2548 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2549 : selbergScaledTerm 100000000 2549 = 39246 := by
      rw [selbergScaledTerm_of_factors _ _ [2549] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2550 : selbergScaledTerm 100000000 2550 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2551 : selbergScaledTerm 100000000 2551 = 39215 := by
      rw [selbergScaledTerm_of_factors _ _ [2551] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2552 : selbergScaledTerm 100000000 2552 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2553 : selbergScaledTerm 100000000 2553 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2554 : selbergScaledTerm 100000000 2554 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2555 : selbergScaledTerm 100000000 2555 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2556 : selbergScaledTerm 100000000 2556 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2557 : selbergScaledTerm 100000000 2557 = 39123 := by
      rw [selbergScaledTerm_of_factors _ _ [2557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2558 : selbergScaledTerm 100000000 2558 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2559 : selbergScaledTerm 100000000 2559 = 58685 := by
      rw [selbergScaledTerm_of_factors _ _ [3,853] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2560 : selbergScaledTerm 100000000 2560 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2528 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2528 1 = 0 := selbergScaledBlock_step b0 h2529
    have b2 : selbergScaledBlock 100000000 2528 2 = 0 := selbergScaledBlock_step b1 h2530
    have b3 : selbergScaledBlock 100000000 2528 3 = 39525 := selbergScaledBlock_step b2 h2531
    have b4 : selbergScaledBlock 100000000 2528 4 = 39525 := selbergScaledBlock_step b3 h2532
    have b5 : selbergScaledBlock 100000000 2528 5 = 81754 := selbergScaledBlock_step b4 h2533
    have b6 : selbergScaledBlock 100000000 2528 6 = 81754 := selbergScaledBlock_step b5 h2534
    have b7 : selbergScaledBlock 100000000 2528 7 = 81754 := selbergScaledBlock_step b6 h2535
    have b8 : selbergScaledBlock 100000000 2528 8 = 81754 := selbergScaledBlock_step b7 h2536
    have b9 : selbergScaledBlock 100000000 2528 9 = 122804 := selbergScaledBlock_step b8 h2537
    have b10 : selbergScaledBlock 100000000 2528 10 = 122804 := selbergScaledBlock_step b9 h2538
    have b11 : selbergScaledBlock 100000000 2528 11 = 162205 := selbergScaledBlock_step b10 h2539
    have b12 : selbergScaledBlock 100000000 2528 12 = 162205 := selbergScaledBlock_step b11 h2540
    have b13 : selbergScaledBlock 100000000 2528 13 = 162205 := selbergScaledBlock_step b12 h2541
    have b14 : selbergScaledBlock 100000000 2528 14 = 162205 := selbergScaledBlock_step b13 h2542
    have b15 : selbergScaledBlock 100000000 2528 15 = 201544 := selbergScaledBlock_step b14 h2543
    have b16 : selbergScaledBlock 100000000 2528 16 = 201544 := selbergScaledBlock_step b15 h2544
    have b17 : selbergScaledBlock 100000000 2528 17 = 250756 := selbergScaledBlock_step b16 h2545
    have b18 : selbergScaledBlock 100000000 2528 18 = 250756 := selbergScaledBlock_step b17 h2546
    have b19 : selbergScaledBlock 100000000 2528 19 = 250756 := selbergScaledBlock_step b18 h2547
    have b20 : selbergScaledBlock 100000000 2528 20 = 250756 := selbergScaledBlock_step b19 h2548
    have b21 : selbergScaledBlock 100000000 2528 21 = 290002 := selbergScaledBlock_step b20 h2549
    have b22 : selbergScaledBlock 100000000 2528 22 = 290002 := selbergScaledBlock_step b21 h2550
    have b23 : selbergScaledBlock 100000000 2528 23 = 329217 := selbergScaledBlock_step b22 h2551
    have b24 : selbergScaledBlock 100000000 2528 24 = 329217 := selbergScaledBlock_step b23 h2552
    have b25 : selbergScaledBlock 100000000 2528 25 = 392348 := selbergScaledBlock_step b24 h2553
    have b26 : selbergScaledBlock 100000000 2528 26 = 392348 := selbergScaledBlock_step b25 h2554
    have b27 : selbergScaledBlock 100000000 2528 27 = 450218 := selbergScaledBlock_step b26 h2555
    have b28 : selbergScaledBlock 100000000 2528 28 = 450218 := selbergScaledBlock_step b27 h2556
    have b29 : selbergScaledBlock 100000000 2528 29 = 489341 := selbergScaledBlock_step b28 h2557
    have b30 : selbergScaledBlock 100000000 2528 30 = 489341 := selbergScaledBlock_step b29 h2558
    have b31 : selbergScaledBlock 100000000 2528 31 = 548026 := selbergScaledBlock_step b30 h2559
    have b32 : selbergScaledBlock 100000000 2528 32 = 548026 := selbergScaledBlock_step b31 h2560
    exact b32
  ·
    have h2561 : selbergScaledTerm 100000000 2561 = 42517 := by
      rw [selbergScaledTerm_of_factors _ _ [13,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2562 : selbergScaledTerm 100000000 2562 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2563 : selbergScaledTerm 100000000 2563 = 43103 := by
      rw [selbergScaledTerm_of_factors _ _ [11,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2564 : selbergScaledTerm 100000000 2564 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2565 : selbergScaledTerm 100000000 2565 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2566 : selbergScaledTerm 100000000 2566 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2567 : selbergScaledTerm 100000000 2567 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [17,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2568 : selbergScaledTerm 100000000 2568 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2569 : selbergScaledTerm 100000000 2569 = 45537 := by
      rw [selbergScaledTerm_of_factors _ _ [7,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2570 : selbergScaledTerm 100000000 2570 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2571 : selbergScaledTerm 100000000 2571 = 58411 := by
      rw [selbergScaledTerm_of_factors _ _ [3,857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2572 : selbergScaledTerm 100000000 2572 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2573 : selbergScaledTerm 100000000 2573 = 40650 := by
      rw [selbergScaledTerm_of_factors _ _ [31,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2574 : selbergScaledTerm 100000000 2574 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2575 : selbergScaledTerm 100000000 2575 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2576 : selbergScaledTerm 100000000 2576 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2577 : selbergScaledTerm 100000000 2577 = 58275 := by
      rw [selbergScaledTerm_of_factors _ _ [3,859] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2578 : selbergScaledTerm 100000000 2578 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2579 : selbergScaledTerm 100000000 2579 = 38789 := by
      rw [selbergScaledTerm_of_factors _ _ [2579] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2580 : selbergScaledTerm 100000000 2580 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2581 : selbergScaledTerm 100000000 2581 = 40584 := by
      rw [selbergScaledTerm_of_factors _ _ [29,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2582 : selbergScaledTerm 100000000 2582 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2583 : selbergScaledTerm 100000000 2583 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2584 : selbergScaledTerm 100000000 2584 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2585 : selbergScaledTerm 100000000 2585 = 54347 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2586 : selbergScaledTerm 100000000 2586 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2587 : selbergScaledTerm 100000000 2587 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [13,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2588 : selbergScaledTerm 100000000 2588 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2589 : selbergScaledTerm 100000000 2589 = 58004 := by
      rw [selbergScaledTerm_of_factors _ _ [3,863] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2590 : selbergScaledTerm 100000000 2590 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2591 : selbergScaledTerm 100000000 2591 = 38610 := by
      rw [selbergScaledTerm_of_factors _ _ [2591] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2592 : selbergScaledTerm 100000000 2592 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2560 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2560 1 = 42517 := selbergScaledBlock_step b0 h2561
    have b2 : selbergScaledBlock 100000000 2560 2 = 42517 := selbergScaledBlock_step b1 h2562
    have b3 : selbergScaledBlock 100000000 2560 3 = 85620 := selbergScaledBlock_step b2 h2563
    have b4 : selbergScaledBlock 100000000 2560 4 = 85620 := selbergScaledBlock_step b3 h2564
    have b5 : selbergScaledBlock 100000000 2560 5 = 85620 := selbergScaledBlock_step b4 h2565
    have b6 : selbergScaledBlock 100000000 2560 6 = 85620 := selbergScaledBlock_step b5 h2566
    have b7 : selbergScaledBlock 100000000 2560 7 = 127286 := selbergScaledBlock_step b6 h2567
    have b8 : selbergScaledBlock 100000000 2560 8 = 127286 := selbergScaledBlock_step b7 h2568
    have b9 : selbergScaledBlock 100000000 2560 9 = 172823 := selbergScaledBlock_step b8 h2569
    have b10 : selbergScaledBlock 100000000 2560 10 = 172823 := selbergScaledBlock_step b9 h2570
    have b11 : selbergScaledBlock 100000000 2560 11 = 231234 := selbergScaledBlock_step b10 h2571
    have b12 : selbergScaledBlock 100000000 2560 12 = 231234 := selbergScaledBlock_step b11 h2572
    have b13 : selbergScaledBlock 100000000 2560 13 = 271884 := selbergScaledBlock_step b12 h2573
    have b14 : selbergScaledBlock 100000000 2560 14 = 271884 := selbergScaledBlock_step b13 h2574
    have b15 : selbergScaledBlock 100000000 2560 15 = 271884 := selbergScaledBlock_step b14 h2575
    have b16 : selbergScaledBlock 100000000 2560 16 = 271884 := selbergScaledBlock_step b15 h2576
    have b17 : selbergScaledBlock 100000000 2560 17 = 330159 := selbergScaledBlock_step b16 h2577
    have b18 : selbergScaledBlock 100000000 2560 18 = 330159 := selbergScaledBlock_step b17 h2578
    have b19 : selbergScaledBlock 100000000 2560 19 = 368948 := selbergScaledBlock_step b18 h2579
    have b20 : selbergScaledBlock 100000000 2560 20 = 368948 := selbergScaledBlock_step b19 h2580
    have b21 : selbergScaledBlock 100000000 2560 21 = 409532 := selbergScaledBlock_step b20 h2581
    have b22 : selbergScaledBlock 100000000 2560 22 = 409532 := selbergScaledBlock_step b21 h2582
    have b23 : selbergScaledBlock 100000000 2560 23 = 409532 := selbergScaledBlock_step b22 h2583
    have b24 : selbergScaledBlock 100000000 2560 24 = 409532 := selbergScaledBlock_step b23 h2584
    have b25 : selbergScaledBlock 100000000 2560 25 = 463879 := selbergScaledBlock_step b24 h2585
    have b26 : selbergScaledBlock 100000000 2560 26 = 463879 := selbergScaledBlock_step b25 h2586
    have b27 : selbergScaledBlock 100000000 2560 27 = 505966 := selbergScaledBlock_step b26 h2587
    have b28 : selbergScaledBlock 100000000 2560 28 = 505966 := selbergScaledBlock_step b27 h2588
    have b29 : selbergScaledBlock 100000000 2560 29 = 563970 := selbergScaledBlock_step b28 h2589
    have b30 : selbergScaledBlock 100000000 2560 30 = 563970 := selbergScaledBlock_step b29 h2590
    have b31 : selbergScaledBlock 100000000 2560 31 = 602580 := selbergScaledBlock_step b30 h2591
    have b32 : selbergScaledBlock 100000000 2560 32 = 602580 := selbergScaledBlock_step b31 h2592
    exact b32
  ·
    have h2593 : selbergScaledTerm 100000000 2593 = 38580 := by
      rw [selbergScaledTerm_of_factors _ _ [2593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2594 : selbergScaledTerm 100000000 2594 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2595 : selbergScaledTerm 100000000 2595 = 72674 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2596 : selbergScaledTerm 100000000 2596 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2597 : selbergScaledTerm 100000000 2597 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2598 : selbergScaledTerm 100000000 2598 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2599 : selbergScaledTerm 100000000 2599 = 40584 := by
      rw [selbergScaledTerm_of_factors _ _ [23,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2600 : selbergScaledTerm 100000000 2600 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2601 : selbergScaledTerm 100000000 2601 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2602 : selbergScaledTerm 100000000 2602 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2603 : selbergScaledTerm 100000000 2603 = 40849 := by
      rw [selbergScaledTerm_of_factors _ _ [19,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2604 : selbergScaledTerm 100000000 2604 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2605 : selbergScaledTerm 100000000 2605 = 48076 := by
      rw [selbergScaledTerm_of_factors _ _ [5,521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2606 : selbergScaledTerm 100000000 2606 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2607 : selbergScaledTerm 100000000 2607 = 64102 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2608 : selbergScaledTerm 100000000 2608 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2609 : selbergScaledTerm 100000000 2609 = 38343 := by
      rw [selbergScaledTerm_of_factors _ _ [2609] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2610 : selbergScaledTerm 100000000 2610 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2611 : selbergScaledTerm 100000000 2611 = 44802 := by
      rw [selbergScaledTerm_of_factors _ _ [7,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2612 : selbergScaledTerm 100000000 2612 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2613 : selbergScaledTerm 100000000 2613 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2614 : selbergScaledTerm 100000000 2614 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2615 : selbergScaledTerm 100000000 2615 = 47892 := by
      rw [selbergScaledTerm_of_factors _ _ [5,523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2616 : selbergScaledTerm 100000000 2616 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2617 : selbergScaledTerm 100000000 2617 = 38226 := by
      rw [selbergScaledTerm_of_factors _ _ [2617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2618 : selbergScaledTerm 100000000 2618 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2619 : selbergScaledTerm 100000000 2619 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2620 : selbergScaledTerm 100000000 2620 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2621 : selbergScaledTerm 100000000 2621 = 38167 := by
      rw [selbergScaledTerm_of_factors _ _ [2621] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2622 : selbergScaledTerm 100000000 2622 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2623 : selbergScaledTerm 100000000 2623 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [43,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2624 : selbergScaledTerm 100000000 2624 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2592 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2592 1 = 38580 := selbergScaledBlock_step b0 h2593
    have b2 : selbergScaledBlock 100000000 2592 2 = 38580 := selbergScaledBlock_step b1 h2594
    have b3 : selbergScaledBlock 100000000 2592 3 = 111254 := selbergScaledBlock_step b2 h2595
    have b4 : selbergScaledBlock 100000000 2592 4 = 111254 := selbergScaledBlock_step b3 h2596
    have b5 : selbergScaledBlock 100000000 2592 5 = 111254 := selbergScaledBlock_step b4 h2597
    have b6 : selbergScaledBlock 100000000 2592 6 = 111254 := selbergScaledBlock_step b5 h2598
    have b7 : selbergScaledBlock 100000000 2592 7 = 151838 := selbergScaledBlock_step b6 h2599
    have b8 : selbergScaledBlock 100000000 2592 8 = 151838 := selbergScaledBlock_step b7 h2600
    have b9 : selbergScaledBlock 100000000 2592 9 = 151838 := selbergScaledBlock_step b8 h2601
    have b10 : selbergScaledBlock 100000000 2592 10 = 151838 := selbergScaledBlock_step b9 h2602
    have b11 : selbergScaledBlock 100000000 2592 11 = 192687 := selbergScaledBlock_step b10 h2603
    have b12 : selbergScaledBlock 100000000 2592 12 = 192687 := selbergScaledBlock_step b11 h2604
    have b13 : selbergScaledBlock 100000000 2592 13 = 240763 := selbergScaledBlock_step b12 h2605
    have b14 : selbergScaledBlock 100000000 2592 14 = 240763 := selbergScaledBlock_step b13 h2606
    have b15 : selbergScaledBlock 100000000 2592 15 = 304865 := selbergScaledBlock_step b14 h2607
    have b16 : selbergScaledBlock 100000000 2592 16 = 304865 := selbergScaledBlock_step b15 h2608
    have b17 : selbergScaledBlock 100000000 2592 17 = 343208 := selbergScaledBlock_step b16 h2609
    have b18 : selbergScaledBlock 100000000 2592 18 = 343208 := selbergScaledBlock_step b17 h2610
    have b19 : selbergScaledBlock 100000000 2592 19 = 388010 := selbergScaledBlock_step b18 h2611
    have b20 : selbergScaledBlock 100000000 2592 20 = 388010 := selbergScaledBlock_step b19 h2612
    have b21 : selbergScaledBlock 100000000 2592 21 = 451141 := selbergScaledBlock_step b20 h2613
    have b22 : selbergScaledBlock 100000000 2592 22 = 451141 := selbergScaledBlock_step b21 h2614
    have b23 : selbergScaledBlock 100000000 2592 23 = 499033 := selbergScaledBlock_step b22 h2615
    have b24 : selbergScaledBlock 100000000 2592 24 = 499033 := selbergScaledBlock_step b23 h2616
    have b25 : selbergScaledBlock 100000000 2592 25 = 537259 := selbergScaledBlock_step b24 h2617
    have b26 : selbergScaledBlock 100000000 2592 26 = 537259 := selbergScaledBlock_step b25 h2618
    have b27 : selbergScaledBlock 100000000 2592 27 = 537259 := selbergScaledBlock_step b26 h2619
    have b28 : selbergScaledBlock 100000000 2592 28 = 537259 := selbergScaledBlock_step b27 h2620
    have b29 : selbergScaledBlock 100000000 2592 29 = 575426 := selbergScaledBlock_step b28 h2621
    have b30 : selbergScaledBlock 100000000 2592 30 = 575426 := selbergScaledBlock_step b29 h2622
    have b31 : selbergScaledBlock 100000000 2592 31 = 615108 := selbergScaledBlock_step b30 h2623
    have b32 : selbergScaledBlock 100000000 2592 32 = 615108 := selbergScaledBlock_step b31 h2624
    exact b32
  ·
    have h2625 : selbergScaledTerm 100000000 2625 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2626 : selbergScaledTerm 100000000 2626 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2627 : selbergScaledTerm 100000000 2627 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [37,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2628 : selbergScaledTerm 100000000 2628 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2629 : selbergScaledTerm 100000000 2629 = 42016 := by
      rw [selbergScaledTerm_of_factors _ _ [11,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2630 : selbergScaledTerm 100000000 2630 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2631 : selbergScaledTerm 100000000 2631 = 57077 := by
      rw [selbergScaledTerm_of_factors _ _ [3,877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2632 : selbergScaledTerm 100000000 2632 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2633 : selbergScaledTerm 100000000 2633 = 37993 := by
      rw [selbergScaledTerm_of_factors _ _ [2633] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2634 : selbergScaledTerm 100000000 2634 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2635 : selbergScaledTerm 100000000 2635 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2636 : selbergScaledTerm 100000000 2636 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2637 : selbergScaledTerm 100000000 2637 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2638 : selbergScaledTerm 100000000 2638 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2639 : selbergScaledTerm 100000000 2639 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2640 : selbergScaledTerm 100000000 2640 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2641 : selbergScaledTerm 100000000 2641 = 40257 := by
      rw [selbergScaledTerm_of_factors _ _ [19,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2642 : selbergScaledTerm 100000000 2642 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2643 : selbergScaledTerm 100000000 2643 = 56818 := by
      rw [selbergScaledTerm_of_factors _ _ [3,881] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2644 : selbergScaledTerm 100000000 2644 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2645 : selbergScaledTerm 100000000 2645 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2646 : selbergScaledTerm 100000000 2646 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2647 : selbergScaledTerm 100000000 2647 = 37792 := by
      rw [selbergScaledTerm_of_factors _ _ [2647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2648 : selbergScaledTerm 100000000 2648 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2649 : selbergScaledTerm 100000000 2649 = 56689 := by
      rw [selbergScaledTerm_of_factors _ _ [3,883] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2650 : selbergScaledTerm 100000000 2650 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2651 : selbergScaledTerm 100000000 2651 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [11,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2652 : selbergScaledTerm 100000000 2652 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2653 : selbergScaledTerm 100000000 2653 = 44091 := by
      rw [selbergScaledTerm_of_factors _ _ [7,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2654 : selbergScaledTerm 100000000 2654 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2655 : selbergScaledTerm 100000000 2655 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2656 : selbergScaledTerm 100000000 2656 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2624 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2624 1 = 0 := selbergScaledBlock_step b0 h2625
    have b2 : selbergScaledBlock 100000000 2624 2 = 0 := selbergScaledBlock_step b1 h2626
    have b3 : selbergScaledBlock 100000000 2624 3 = 39682 := selbergScaledBlock_step b2 h2627
    have b4 : selbergScaledBlock 100000000 2624 4 = 39682 := selbergScaledBlock_step b3 h2628
    have b5 : selbergScaledBlock 100000000 2624 5 = 81698 := selbergScaledBlock_step b4 h2629
    have b6 : selbergScaledBlock 100000000 2624 6 = 81698 := selbergScaledBlock_step b5 h2630
    have b7 : selbergScaledBlock 100000000 2624 7 = 138775 := selbergScaledBlock_step b6 h2631
    have b8 : selbergScaledBlock 100000000 2624 8 = 138775 := selbergScaledBlock_step b7 h2632
    have b9 : selbergScaledBlock 100000000 2624 9 = 176768 := selbergScaledBlock_step b8 h2633
    have b10 : selbergScaledBlock 100000000 2624 10 = 176768 := selbergScaledBlock_step b9 h2634
    have b11 : selbergScaledBlock 100000000 2624 11 = 228851 := selbergScaledBlock_step b10 h2635
    have b12 : selbergScaledBlock 100000000 2624 12 = 228851 := selbergScaledBlock_step b11 h2636
    have b13 : selbergScaledBlock 100000000 2624 13 = 228851 := selbergScaledBlock_step b12 h2637
    have b14 : selbergScaledBlock 100000000 2624 14 = 228851 := selbergScaledBlock_step b13 h2638
    have b15 : selbergScaledBlock 100000000 2624 15 = 278454 := selbergScaledBlock_step b14 h2639
    have b16 : selbergScaledBlock 100000000 2624 16 = 278454 := selbergScaledBlock_step b15 h2640
    have b17 : selbergScaledBlock 100000000 2624 17 = 318711 := selbergScaledBlock_step b16 h2641
    have b18 : selbergScaledBlock 100000000 2624 18 = 318711 := selbergScaledBlock_step b17 h2642
    have b19 : selbergScaledBlock 100000000 2624 19 = 375529 := selbergScaledBlock_step b18 h2643
    have b20 : selbergScaledBlock 100000000 2624 20 = 375529 := selbergScaledBlock_step b19 h2644
    have b21 : selbergScaledBlock 100000000 2624 21 = 375529 := selbergScaledBlock_step b20 h2645
    have b22 : selbergScaledBlock 100000000 2624 22 = 375529 := selbergScaledBlock_step b21 h2646
    have b23 : selbergScaledBlock 100000000 2624 23 = 413321 := selbergScaledBlock_step b22 h2647
    have b24 : selbergScaledBlock 100000000 2624 24 = 413321 := selbergScaledBlock_step b23 h2648
    have b25 : selbergScaledBlock 100000000 2624 25 = 470010 := selbergScaledBlock_step b24 h2649
    have b26 : selbergScaledBlock 100000000 2624 26 = 470010 := selbergScaledBlock_step b25 h2650
    have b27 : selbergScaledBlock 100000000 2624 27 = 511676 := selbergScaledBlock_step b26 h2651
    have b28 : selbergScaledBlock 100000000 2624 28 = 511676 := selbergScaledBlock_step b27 h2652
    have b29 : selbergScaledBlock 100000000 2624 29 = 555767 := selbergScaledBlock_step b28 h2653
    have b30 : selbergScaledBlock 100000000 2624 30 = 555767 := selbergScaledBlock_step b29 h2654
    have b31 : selbergScaledBlock 100000000 2624 31 = 555767 := selbergScaledBlock_step b30 h2655
    have b32 : selbergScaledBlock 100000000 2624 32 = 555767 := selbergScaledBlock_step b31 h2656
    exact b32
  ·
    have h2657 : selbergScaledTerm 100000000 2657 = 37650 := by
      rw [selbergScaledTerm_of_factors _ _ [2657] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2658 : selbergScaledTerm 100000000 2658 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2659 : selbergScaledTerm 100000000 2659 = 37622 := by
      rw [selbergScaledTerm_of_factors _ _ [2659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2660 : selbergScaledTerm 100000000 2660 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2661 : selbergScaledTerm 100000000 2661 = 56433 := by
      rw [selbergScaledTerm_of_factors _ _ [3,887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2662 : selbergScaledTerm 100000000 2662 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2663 : selbergScaledTerm 100000000 2663 = 37565 := by
      rw [selbergScaledTerm_of_factors _ _ [2663] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2664 : selbergScaledTerm 100000000 2664 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2665 : selbergScaledTerm 100000000 2665 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2666 : selbergScaledTerm 100000000 2666 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2667 : selbergScaledTerm 100000000 2667 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2668 : selbergScaledTerm 100000000 2668 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2669 : selbergScaledTerm 100000000 2669 = 40064 := by
      rw [selbergScaledTerm_of_factors _ _ [17,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2670 : selbergScaledTerm 100000000 2670 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2671 : selbergScaledTerm 100000000 2671 = 37453 := by
      rw [selbergScaledTerm_of_factors _ _ [2671] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2672 : selbergScaledTerm 100000000 2672 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2673 : selbergScaledTerm 100000000 2673 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2674 : selbergScaledTerm 100000000 2674 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2675 : selbergScaledTerm 100000000 2675 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2676 : selbergScaledTerm 100000000 2676 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2677 : selbergScaledTerm 100000000 2677 = 37369 := by
      rw [selbergScaledTerm_of_factors _ _ [2677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2678 : selbergScaledTerm 100000000 2678 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2679 : selbergScaledTerm 100000000 2679 = 60386 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2680 : selbergScaledTerm 100000000 2680 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2681 : selbergScaledTerm 100000000 2681 = 43630 := by
      rw [selbergScaledTerm_of_factors _ _ [7,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2682 : selbergScaledTerm 100000000 2682 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2683 : selbergScaledTerm 100000000 2683 = 37285 := by
      rw [selbergScaledTerm_of_factors _ _ [2683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2684 : selbergScaledTerm 100000000 2684 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2685 : selbergScaledTerm 100000000 2685 = 70224 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2686 : selbergScaledTerm 100000000 2686 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2687 : selbergScaledTerm 100000000 2687 = 37230 := by
      rw [selbergScaledTerm_of_factors _ _ [2687] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2688 : selbergScaledTerm 100000000 2688 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2656 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2656 1 = 37650 := selbergScaledBlock_step b0 h2657
    have b2 : selbergScaledBlock 100000000 2656 2 = 37650 := selbergScaledBlock_step b1 h2658
    have b3 : selbergScaledBlock 100000000 2656 3 = 75272 := selbergScaledBlock_step b2 h2659
    have b4 : selbergScaledBlock 100000000 2656 4 = 75272 := selbergScaledBlock_step b3 h2660
    have b5 : selbergScaledBlock 100000000 2656 5 = 131705 := selbergScaledBlock_step b4 h2661
    have b6 : selbergScaledBlock 100000000 2656 6 = 131705 := selbergScaledBlock_step b5 h2662
    have b7 : selbergScaledBlock 100000000 2656 7 = 169270 := selbergScaledBlock_step b6 h2663
    have b8 : selbergScaledBlock 100000000 2656 8 = 169270 := selbergScaledBlock_step b7 h2664
    have b9 : selbergScaledBlock 100000000 2656 9 = 221353 := selbergScaledBlock_step b8 h2665
    have b10 : selbergScaledBlock 100000000 2656 10 = 221353 := selbergScaledBlock_step b9 h2666
    have b11 : selbergScaledBlock 100000000 2656 11 = 287490 := selbergScaledBlock_step b10 h2667
    have b12 : selbergScaledBlock 100000000 2656 12 = 287490 := selbergScaledBlock_step b11 h2668
    have b13 : selbergScaledBlock 100000000 2656 13 = 327554 := selbergScaledBlock_step b12 h2669
    have b14 : selbergScaledBlock 100000000 2656 14 = 327554 := selbergScaledBlock_step b13 h2670
    have b15 : selbergScaledBlock 100000000 2656 15 = 365007 := selbergScaledBlock_step b14 h2671
    have b16 : selbergScaledBlock 100000000 2656 16 = 365007 := selbergScaledBlock_step b15 h2672
    have b17 : selbergScaledBlock 100000000 2656 17 = 365007 := selbergScaledBlock_step b16 h2673
    have b18 : selbergScaledBlock 100000000 2656 18 = 365007 := selbergScaledBlock_step b17 h2674
    have b19 : selbergScaledBlock 100000000 2656 19 = 365007 := selbergScaledBlock_step b18 h2675
    have b20 : selbergScaledBlock 100000000 2656 20 = 365007 := selbergScaledBlock_step b19 h2676
    have b21 : selbergScaledBlock 100000000 2656 21 = 402376 := selbergScaledBlock_step b20 h2677
    have b22 : selbergScaledBlock 100000000 2656 22 = 402376 := selbergScaledBlock_step b21 h2678
    have b23 : selbergScaledBlock 100000000 2656 23 = 462762 := selbergScaledBlock_step b22 h2679
    have b24 : selbergScaledBlock 100000000 2656 24 = 462762 := selbergScaledBlock_step b23 h2680
    have b25 : selbergScaledBlock 100000000 2656 25 = 506392 := selbergScaledBlock_step b24 h2681
    have b26 : selbergScaledBlock 100000000 2656 26 = 506392 := selbergScaledBlock_step b25 h2682
    have b27 : selbergScaledBlock 100000000 2656 27 = 543677 := selbergScaledBlock_step b26 h2683
    have b28 : selbergScaledBlock 100000000 2656 28 = 543677 := selbergScaledBlock_step b27 h2684
    have b29 : selbergScaledBlock 100000000 2656 29 = 613901 := selbergScaledBlock_step b28 h2685
    have b30 : selbergScaledBlock 100000000 2656 30 = 613901 := selbergScaledBlock_step b29 h2686
    have b31 : selbergScaledBlock 100000000 2656 31 = 651131 := selbergScaledBlock_step b30 h2687
    have b32 : selbergScaledBlock 100000000 2656 32 = 651131 := selbergScaledBlock_step b31 h2688
    exact b32
  ·
    have h2689 : selbergScaledTerm 100000000 2689 = 37202 := by
      rw [selbergScaledTerm_of_factors _ _ [2689] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2690 : selbergScaledTerm 100000000 2690 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2691 : selbergScaledTerm 100000000 2691 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2692 : selbergScaledTerm 100000000 2692 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2693 : selbergScaledTerm 100000000 2693 = 37147 := by
      rw [selbergScaledTerm_of_factors _ _ [2693] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2694 : selbergScaledTerm 100000000 2694 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2695 : selbergScaledTerm 100000000 2695 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2696 : selbergScaledTerm 100000000 2696 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2697 : selbergScaledTerm 100000000 2697 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [3,29,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2698 : selbergScaledTerm 100000000 2698 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2699 : selbergScaledTerm 100000000 2699 = 37064 := by
      rw [selbergScaledTerm_of_factors _ _ [2699] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2700 : selbergScaledTerm 100000000 2700 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2701 : selbergScaledTerm 100000000 2701 = 38580 := by
      rw [selbergScaledTerm_of_factors _ _ [37,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2702 : selbergScaledTerm 100000000 2702 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2703 : selbergScaledTerm 100000000 2703 = 60096 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2704 : selbergScaledTerm 100000000 2704 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2705 : selbergScaledTerm 100000000 2705 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [5,541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2706 : selbergScaledTerm 100000000 2706 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2707 : selbergScaledTerm 100000000 2707 = 36954 := by
      rw [selbergScaledTerm_of_factors _ _ [2707] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2708 : selbergScaledTerm 100000000 2708 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2709 : selbergScaledTerm 100000000 2709 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2710 : selbergScaledTerm 100000000 2710 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2711 : selbergScaledTerm 100000000 2711 = 36900 := by
      rw [selbergScaledTerm_of_factors _ _ [2711] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2712 : selbergScaledTerm 100000000 2712 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2713 : selbergScaledTerm 100000000 2713 = 36873 := by
      rw [selbergScaledTerm_of_factors _ _ [2713] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2714 : selbergScaledTerm 100000000 2714 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2715 : selbergScaledTerm 100000000 2715 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2716 : selbergScaledTerm 100000000 2716 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2717 : selbergScaledTerm 100000000 2717 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [11,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2718 : selbergScaledTerm 100000000 2718 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2719 : selbergScaledTerm 100000000 2719 = 36791 := by
      rw [selbergScaledTerm_of_factors _ _ [2719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2720 : selbergScaledTerm 100000000 2720 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2688 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2688 1 = 37202 := selbergScaledBlock_step b0 h2689
    have b2 : selbergScaledBlock 100000000 2688 2 = 37202 := selbergScaledBlock_step b1 h2690
    have b3 : selbergScaledBlock 100000000 2688 3 = 37202 := selbergScaledBlock_step b2 h2691
    have b4 : selbergScaledBlock 100000000 2688 4 = 37202 := selbergScaledBlock_step b3 h2692
    have b5 : selbergScaledBlock 100000000 2688 5 = 74349 := selbergScaledBlock_step b4 h2693
    have b6 : selbergScaledBlock 100000000 2688 6 = 74349 := selbergScaledBlock_step b5 h2694
    have b7 : selbergScaledBlock 100000000 2688 7 = 74349 := selbergScaledBlock_step b6 h2695
    have b8 : selbergScaledBlock 100000000 2688 8 = 74349 := selbergScaledBlock_step b7 h2696
    have b9 : selbergScaledBlock 100000000 2688 9 = 133872 := selbergScaledBlock_step b8 h2697
    have b10 : selbergScaledBlock 100000000 2688 10 = 133872 := selbergScaledBlock_step b9 h2698
    have b11 : selbergScaledBlock 100000000 2688 11 = 170936 := selbergScaledBlock_step b10 h2699
    have b12 : selbergScaledBlock 100000000 2688 12 = 170936 := selbergScaledBlock_step b11 h2700
    have b13 : selbergScaledBlock 100000000 2688 13 = 209516 := selbergScaledBlock_step b12 h2701
    have b14 : selbergScaledBlock 100000000 2688 14 = 209516 := selbergScaledBlock_step b13 h2702
    have b15 : selbergScaledBlock 100000000 2688 15 = 269612 := selbergScaledBlock_step b14 h2703
    have b16 : selbergScaledBlock 100000000 2688 16 = 269612 := selbergScaledBlock_step b15 h2704
    have b17 : selbergScaledBlock 100000000 2688 17 = 315908 := selbergScaledBlock_step b16 h2705
    have b18 : selbergScaledBlock 100000000 2688 18 = 315908 := selbergScaledBlock_step b17 h2706
    have b19 : selbergScaledBlock 100000000 2688 19 = 352862 := selbergScaledBlock_step b18 h2707
    have b20 : selbergScaledBlock 100000000 2688 20 = 352862 := selbergScaledBlock_step b19 h2708
    have b21 : selbergScaledBlock 100000000 2688 21 = 352862 := selbergScaledBlock_step b20 h2709
    have b22 : selbergScaledBlock 100000000 2688 22 = 352862 := selbergScaledBlock_step b21 h2710
    have b23 : selbergScaledBlock 100000000 2688 23 = 389762 := selbergScaledBlock_step b22 h2711
    have b24 : selbergScaledBlock 100000000 2688 24 = 389762 := selbergScaledBlock_step b23 h2712
    have b25 : selbergScaledBlock 100000000 2688 25 = 426635 := selbergScaledBlock_step b24 h2713
    have b26 : selbergScaledBlock 100000000 2688 26 = 426635 := selbergScaledBlock_step b25 h2714
    have b27 : selbergScaledBlock 100000000 2688 27 = 496079 := selbergScaledBlock_step b26 h2715
    have b28 : selbergScaledBlock 100000000 2688 28 = 496079 := selbergScaledBlock_step b27 h2716
    have b29 : selbergScaledBlock 100000000 2688 29 = 542375 := selbergScaledBlock_step b28 h2717
    have b30 : selbergScaledBlock 100000000 2688 30 = 542375 := selbergScaledBlock_step b29 h2718
    have b31 : selbergScaledBlock 100000000 2688 31 = 579166 := selbergScaledBlock_step b30 h2719
    have b32 : selbergScaledBlock 100000000 2688 32 = 579166 := selbergScaledBlock_step b31 h2720
    exact b32
  ·
    have h2721 : selbergScaledTerm 100000000 2721 = 55187 := by
      rw [selbergScaledTerm_of_factors _ _ [3,907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2722 : selbergScaledTerm 100000000 2722 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2723 : selbergScaledTerm 100000000 2723 = 42955 := by
      rw [selbergScaledTerm_of_factors _ _ [7,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2724 : selbergScaledTerm 100000000 2724 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2725 : selbergScaledTerm 100000000 2725 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2726 : selbergScaledTerm 100000000 2726 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2727 : selbergScaledTerm 100000000 2727 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2728 : selbergScaledTerm 100000000 2728 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2729 : selbergScaledTerm 100000000 2729 = 36656 := by
      rw [selbergScaledTerm_of_factors _ _ [2729] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2730 : selbergScaledTerm 100000000 2730 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2731 : selbergScaledTerm 100000000 2731 = 36630 := by
      rw [selbergScaledTerm_of_factors _ _ [2731] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2732 : selbergScaledTerm 100000000 2732 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2733 : selbergScaledTerm 100000000 2733 = 54945 := by
      rw [selbergScaledTerm_of_factors _ _ [3,911] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2734 : selbergScaledTerm 100000000 2734 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2735 : selbergScaledTerm 100000000 2735 = 45787 := by
      rw [selbergScaledTerm_of_factors _ _ [5,547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2736 : selbergScaledTerm 100000000 2736 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2737 : selbergScaledTerm 100000000 2737 = 47348 := by
      rw [selbergScaledTerm_of_factors _ _ [7,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2738 : selbergScaledTerm 100000000 2738 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2739 : selbergScaledTerm 100000000 2739 = 60975 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2740 : selbergScaledTerm 100000000 2740 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2741 : selbergScaledTerm 100000000 2741 = 36496 := by
      rw [selbergScaledTerm_of_factors _ _ [2741] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2742 : selbergScaledTerm 100000000 2742 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2743 : selbergScaledTerm 100000000 2743 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [13,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2744 : selbergScaledTerm 100000000 2744 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2745 : selbergScaledTerm 100000000 2745 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2746 : selbergScaledTerm 100000000 2746 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2747 : selbergScaledTerm 100000000 2747 = 37878 := by
      rw [selbergScaledTerm_of_factors _ _ [41,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2748 : selbergScaledTerm 100000000 2748 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2749 : selbergScaledTerm 100000000 2749 = 36390 := by
      rw [selbergScaledTerm_of_factors _ _ [2749] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2750 : selbergScaledTerm 100000000 2750 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2751 : selbergScaledTerm 100000000 2751 = 64102 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2752 : selbergScaledTerm 100000000 2752 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2720 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2720 1 = 55187 := selbergScaledBlock_step b0 h2721
    have b2 : selbergScaledBlock 100000000 2720 2 = 55187 := selbergScaledBlock_step b1 h2722
    have b3 : selbergScaledBlock 100000000 2720 3 = 98142 := selbergScaledBlock_step b2 h2723
    have b4 : selbergScaledBlock 100000000 2720 4 = 98142 := selbergScaledBlock_step b3 h2724
    have b5 : selbergScaledBlock 100000000 2720 5 = 98142 := selbergScaledBlock_step b4 h2725
    have b6 : selbergScaledBlock 100000000 2720 6 = 98142 := selbergScaledBlock_step b5 h2726
    have b7 : selbergScaledBlock 100000000 2720 7 = 98142 := selbergScaledBlock_step b6 h2727
    have b8 : selbergScaledBlock 100000000 2720 8 = 98142 := selbergScaledBlock_step b7 h2728
    have b9 : selbergScaledBlock 100000000 2720 9 = 134798 := selbergScaledBlock_step b8 h2729
    have b10 : selbergScaledBlock 100000000 2720 10 = 134798 := selbergScaledBlock_step b9 h2730
    have b11 : selbergScaledBlock 100000000 2720 11 = 171428 := selbergScaledBlock_step b10 h2731
    have b12 : selbergScaledBlock 100000000 2720 12 = 171428 := selbergScaledBlock_step b11 h2732
    have b13 : selbergScaledBlock 100000000 2720 13 = 226373 := selbergScaledBlock_step b12 h2733
    have b14 : selbergScaledBlock 100000000 2720 14 = 226373 := selbergScaledBlock_step b13 h2734
    have b15 : selbergScaledBlock 100000000 2720 15 = 272160 := selbergScaledBlock_step b14 h2735
    have b16 : selbergScaledBlock 100000000 2720 16 = 272160 := selbergScaledBlock_step b15 h2736
    have b17 : selbergScaledBlock 100000000 2720 17 = 319508 := selbergScaledBlock_step b16 h2737
    have b18 : selbergScaledBlock 100000000 2720 18 = 319508 := selbergScaledBlock_step b17 h2738
    have b19 : selbergScaledBlock 100000000 2720 19 = 380483 := selbergScaledBlock_step b18 h2739
    have b20 : selbergScaledBlock 100000000 2720 20 = 380483 := selbergScaledBlock_step b19 h2740
    have b21 : selbergScaledBlock 100000000 2720 21 = 416979 := selbergScaledBlock_step b20 h2741
    have b22 : selbergScaledBlock 100000000 2720 22 = 416979 := selbergScaledBlock_step b21 h2742
    have b23 : selbergScaledBlock 100000000 2720 23 = 456661 := selbergScaledBlock_step b22 h2743
    have b24 : selbergScaledBlock 100000000 2720 24 = 456661 := selbergScaledBlock_step b23 h2744
    have b25 : selbergScaledBlock 100000000 2720 25 = 456661 := selbergScaledBlock_step b24 h2745
    have b26 : selbergScaledBlock 100000000 2720 26 = 456661 := selbergScaledBlock_step b25 h2746
    have b27 : selbergScaledBlock 100000000 2720 27 = 494539 := selbergScaledBlock_step b26 h2747
    have b28 : selbergScaledBlock 100000000 2720 28 = 494539 := selbergScaledBlock_step b27 h2748
    have b29 : selbergScaledBlock 100000000 2720 29 = 530929 := selbergScaledBlock_step b28 h2749
    have b30 : selbergScaledBlock 100000000 2720 30 = 530929 := selbergScaledBlock_step b29 h2750
    have b31 : selbergScaledBlock 100000000 2720 31 = 595031 := selbergScaledBlock_step b30 h2751
    have b32 : selbergScaledBlock 100000000 2720 32 = 595031 := selbergScaledBlock_step b31 h2752
    exact b32
  ·
    have h2753 : selbergScaledTerm 100000000 2753 = 36337 := by
      rw [selbergScaledTerm_of_factors _ _ [2753] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2754 : selbergScaledTerm 100000000 2754 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2755 : selbergScaledTerm 100000000 2755 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [5,19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2756 : selbergScaledTerm 100000000 2756 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2757 : selbergScaledTerm 100000000 2757 = 54466 := by
      rw [selbergScaledTerm_of_factors _ _ [3,919] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2758 : selbergScaledTerm 100000000 2758 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2759 : selbergScaledTerm 100000000 2759 = 37878 := by
      rw [selbergScaledTerm_of_factors _ _ [31,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2760 : selbergScaledTerm 100000000 2760 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2761 : selbergScaledTerm 100000000 2761 = 40000 := by
      rw [selbergScaledTerm_of_factors _ _ [11,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2762 : selbergScaledTerm 100000000 2762 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2763 : selbergScaledTerm 100000000 2763 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2764 : selbergScaledTerm 100000000 2764 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2765 : selbergScaledTerm 100000000 2765 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2766 : selbergScaledTerm 100000000 2766 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2767 : selbergScaledTerm 100000000 2767 = 36153 := by
      rw [selbergScaledTerm_of_factors _ _ [2767] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2768 : selbergScaledTerm 100000000 2768 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2769 : selbergScaledTerm 100000000 2769 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2770 : selbergScaledTerm 100000000 2770 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2771 : selbergScaledTerm 100000000 2771 = 38580 := by
      rw [selbergScaledTerm_of_factors _ _ [17,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2772 : selbergScaledTerm 100000000 2772 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2773 : selbergScaledTerm 100000000 2773 = 37481 := by
      rw [selbergScaledTerm_of_factors _ _ [47,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2774 : selbergScaledTerm 100000000 2774 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2775 : selbergScaledTerm 100000000 2775 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2776 : selbergScaledTerm 100000000 2776 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2777 : selbergScaledTerm 100000000 2777 = 36023 := by
      rw [selbergScaledTerm_of_factors _ _ [2777] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2778 : selbergScaledTerm 100000000 2778 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2779 : selbergScaledTerm 100000000 2779 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [7,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2780 : selbergScaledTerm 100000000 2780 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2781 : selbergScaledTerm 100000000 2781 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2782 : selbergScaledTerm 100000000 2782 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2783 : selbergScaledTerm 100000000 2783 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2784 : selbergScaledTerm 100000000 2784 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2752 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2752 1 = 36337 := selbergScaledBlock_step b0 h2753
    have b2 : selbergScaledBlock 100000000 2752 2 = 36337 := selbergScaledBlock_step b1 h2754
    have b3 : selbergScaledBlock 100000000 2752 3 = 85940 := selbergScaledBlock_step b2 h2755
    have b4 : selbergScaledBlock 100000000 2752 4 = 85940 := selbergScaledBlock_step b3 h2756
    have b5 : selbergScaledBlock 100000000 2752 5 = 140406 := selbergScaledBlock_step b4 h2757
    have b6 : selbergScaledBlock 100000000 2752 6 = 140406 := selbergScaledBlock_step b5 h2758
    have b7 : selbergScaledBlock 100000000 2752 7 = 178284 := selbergScaledBlock_step b6 h2759
    have b8 : selbergScaledBlock 100000000 2752 8 = 178284 := selbergScaledBlock_step b7 h2760
    have b9 : selbergScaledBlock 100000000 2752 9 = 218284 := selbergScaledBlock_step b8 h2761
    have b10 : selbergScaledBlock 100000000 2752 10 = 218284 := selbergScaledBlock_step b9 h2762
    have b11 : selbergScaledBlock 100000000 2752 11 = 218284 := selbergScaledBlock_step b10 h2763
    have b12 : selbergScaledBlock 100000000 2752 12 = 218284 := selbergScaledBlock_step b11 h2764
    have b13 : selbergScaledBlock 100000000 2752 13 = 271702 := selbergScaledBlock_step b12 h2765
    have b14 : selbergScaledBlock 100000000 2752 14 = 271702 := selbergScaledBlock_step b13 h2766
    have b15 : selbergScaledBlock 100000000 2752 15 = 307855 := selbergScaledBlock_step b14 h2767
    have b16 : selbergScaledBlock 100000000 2752 16 = 307855 := selbergScaledBlock_step b15 h2768
    have b17 : selbergScaledBlock 100000000 2752 17 = 367378 := selbergScaledBlock_step b16 h2769
    have b18 : selbergScaledBlock 100000000 2752 18 = 367378 := selbergScaledBlock_step b17 h2770
    have b19 : selbergScaledBlock 100000000 2752 19 = 405958 := selbergScaledBlock_step b18 h2771
    have b20 : selbergScaledBlock 100000000 2752 20 = 405958 := selbergScaledBlock_step b19 h2772
    have b21 : selbergScaledBlock 100000000 2752 21 = 443439 := selbergScaledBlock_step b20 h2773
    have b22 : selbergScaledBlock 100000000 2752 22 = 443439 := selbergScaledBlock_step b21 h2774
    have b23 : selbergScaledBlock 100000000 2752 23 = 443439 := selbergScaledBlock_step b22 h2775
    have b24 : selbergScaledBlock 100000000 2752 24 = 443439 := selbergScaledBlock_step b23 h2776
    have b25 : selbergScaledBlock 100000000 2752 25 = 479462 := selbergScaledBlock_step b24 h2777
    have b26 : selbergScaledBlock 100000000 2752 26 = 479462 := selbergScaledBlock_step b25 h2778
    have b27 : selbergScaledBlock 100000000 2752 27 = 521549 := selbergScaledBlock_step b26 h2779
    have b28 : selbergScaledBlock 100000000 2752 28 = 521549 := selbergScaledBlock_step b27 h2780
    have b29 : selbergScaledBlock 100000000 2752 29 = 521549 := selbergScaledBlock_step b28 h2781
    have b30 : selbergScaledBlock 100000000 2752 30 = 521549 := selbergScaledBlock_step b29 h2782
    have b31 : selbergScaledBlock 100000000 2752 31 = 521549 := selbergScaledBlock_step b30 h2783
    have b32 : selbergScaledBlock 100000000 2752 32 = 521549 := selbergScaledBlock_step b31 h2784
    exact b32

end Subcubic.SelbergFinite
