import Subcubic.UpsilonPrefixPart12

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_14 :
    upsilonUpperBlock 100000000 2560 32 = 1813023309 ∧
    upsilonUpperBlock 100000000 2592 32 = 1957592746 ∧
    upsilonUpperBlock 100000000 2624 32 = 1745522978 ∧
    upsilonUpperBlock 100000000 2656 32 = 2138853865 ∧
    upsilonUpperBlock 100000000 2688 32 = 1880675248 ∧
    upsilonUpperBlock 100000000 2720 32 = 1991962333 ∧
    upsilonUpperBlock 100000000 2752 32 = 1710244957 ∧
    upsilonUpperBlock 100000000 2784 32 = 2033997860 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2561 : upsilonUpperTerm 100000000 2561 = 117857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2562 : upsilonUpperTerm 100000000 2562 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2563 : upsilonUpperTerm 100000000 2563 = 121034483 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2564 : upsilonUpperTerm 100000000 2564 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2565 : upsilonUpperTerm 100000000 2565 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2566 : upsilonUpperTerm 100000000 2566 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2567 : upsilonUpperTerm 100000000 2567 = 114000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2568 : upsilonUpperTerm 100000000 2568 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2569 : upsilonUpperTerm 100000000 2569 = 134061931 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,367] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2570 : upsilonUpperTerm 100000000 2570 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2571 : upsilonUpperTerm 100000000 2571 = 200467290 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,857] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2572 : upsilonUpperTerm 100000000 2572 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2573 : upsilonUpperTerm 100000000 2573 = 109268293 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2574 : upsilonUpperTerm 100000000 2574 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2575 : upsilonUpperTerm 100000000 2575 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2576 : upsilonUpperTerm 100000000 2576 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2577 : upsilonUpperTerm 100000000 2577 = 200466201 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,859] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2578 : upsilonUpperTerm 100000000 2578 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2579 : upsilonUpperTerm 100000000 2579 = 100077580 := by
      rw [upsilonUpperTerm_of_factors _ _ [2579] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2580 : upsilonUpperTerm 100000000 2580 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2581 : upsilonUpperTerm 100000000 2581 = 109577923 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2582 : upsilonUpperTerm 100000000 2582 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2583 : upsilonUpperTerm 100000000 2583 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2584 : upsilonUpperTerm 100000000 2584 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2585 : upsilonUpperTerm 100000000 2585 = 187826087 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2586 : upsilonUpperTerm 100000000 2586 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2587 : upsilonUpperTerm 100000000 2587 = 117845118 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2588 : upsilonUpperTerm 100000000 2588 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2589 : upsilonUpperTerm 100000000 2589 = 200464038 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,863] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2590 : upsilonUpperTerm 100000000 2590 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2591 : upsilonUpperTerm 100000000 2591 = 100077221 := by
      rw [upsilonUpperTerm_of_factors _ _ [2591] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2592 : upsilonUpperTerm 100000000 2592 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2560 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2560 1 = 117857143 := upsilonUpperBlock_step b0 h2561
    have b2 : upsilonUpperBlock 100000000 2560 2 = 117857143 := upsilonUpperBlock_step b1 h2562
    have b3 : upsilonUpperBlock 100000000 2560 3 = 238891626 := upsilonUpperBlock_step b2 h2563
    have b4 : upsilonUpperBlock 100000000 2560 4 = 238891626 := upsilonUpperBlock_step b3 h2564
    have b5 : upsilonUpperBlock 100000000 2560 5 = 238891626 := upsilonUpperBlock_step b4 h2565
    have b6 : upsilonUpperBlock 100000000 2560 6 = 238891626 := upsilonUpperBlock_step b5 h2566
    have b7 : upsilonUpperBlock 100000000 2560 7 = 352891627 := upsilonUpperBlock_step b6 h2567
    have b8 : upsilonUpperBlock 100000000 2560 8 = 352891627 := upsilonUpperBlock_step b7 h2568
    have b9 : upsilonUpperBlock 100000000 2560 9 = 486953558 := upsilonUpperBlock_step b8 h2569
    have b10 : upsilonUpperBlock 100000000 2560 10 = 486953558 := upsilonUpperBlock_step b9 h2570
    have b11 : upsilonUpperBlock 100000000 2560 11 = 687420848 := upsilonUpperBlock_step b10 h2571
    have b12 : upsilonUpperBlock 100000000 2560 12 = 687420848 := upsilonUpperBlock_step b11 h2572
    have b13 : upsilonUpperBlock 100000000 2560 13 = 796689141 := upsilonUpperBlock_step b12 h2573
    have b14 : upsilonUpperBlock 100000000 2560 14 = 796689141 := upsilonUpperBlock_step b13 h2574
    have b15 : upsilonUpperBlock 100000000 2560 15 = 796689141 := upsilonUpperBlock_step b14 h2575
    have b16 : upsilonUpperBlock 100000000 2560 16 = 796689141 := upsilonUpperBlock_step b15 h2576
    have b17 : upsilonUpperBlock 100000000 2560 17 = 997155342 := upsilonUpperBlock_step b16 h2577
    have b18 : upsilonUpperBlock 100000000 2560 18 = 997155342 := upsilonUpperBlock_step b17 h2578
    have b19 : upsilonUpperBlock 100000000 2560 19 = 1097232922 := upsilonUpperBlock_step b18 h2579
    have b20 : upsilonUpperBlock 100000000 2560 20 = 1097232922 := upsilonUpperBlock_step b19 h2580
    have b21 : upsilonUpperBlock 100000000 2560 21 = 1206810845 := upsilonUpperBlock_step b20 h2581
    have b22 : upsilonUpperBlock 100000000 2560 22 = 1206810845 := upsilonUpperBlock_step b21 h2582
    have b23 : upsilonUpperBlock 100000000 2560 23 = 1206810845 := upsilonUpperBlock_step b22 h2583
    have b24 : upsilonUpperBlock 100000000 2560 24 = 1206810845 := upsilonUpperBlock_step b23 h2584
    have b25 : upsilonUpperBlock 100000000 2560 25 = 1394636932 := upsilonUpperBlock_step b24 h2585
    have b26 : upsilonUpperBlock 100000000 2560 26 = 1394636932 := upsilonUpperBlock_step b25 h2586
    have b27 : upsilonUpperBlock 100000000 2560 27 = 1512482050 := upsilonUpperBlock_step b26 h2587
    have b28 : upsilonUpperBlock 100000000 2560 28 = 1512482050 := upsilonUpperBlock_step b27 h2588
    have b29 : upsilonUpperBlock 100000000 2560 29 = 1712946088 := upsilonUpperBlock_step b28 h2589
    have b30 : upsilonUpperBlock 100000000 2560 30 = 1712946088 := upsilonUpperBlock_step b29 h2590
    have b31 : upsilonUpperBlock 100000000 2560 31 = 1813023309 := upsilonUpperBlock_step b30 h2591
    have b32 : upsilonUpperBlock 100000000 2560 32 = 1813023309 := upsilonUpperBlock_step b31 h2592
    exact b32
  ·
    have h2593 : upsilonUpperTerm 100000000 2593 = 100077161 := by
      rw [upsilonUpperTerm_of_factors _ _ [2593] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2594 : upsilonUpperTerm 100000000 2594 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2595 : upsilonUpperTerm 100000000 2595 = 303488373 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2596 : upsilonUpperTerm 100000000 2596 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2597 : upsilonUpperTerm 100000000 2597 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2598 : upsilonUpperTerm 100000000 2598 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2599 : upsilonUpperTerm 100000000 2599 = 111038962 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2600 : upsilonUpperTerm 100000000 2600 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2601 : upsilonUpperTerm 100000000 2601 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2602 : upsilonUpperTerm 100000000 2602 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2603 : upsilonUpperTerm 100000000 2603 = 112745099 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2604 : upsilonUpperTerm 100000000 2604 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2605 : upsilonUpperTerm 100000000 2605 = 150576924 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,521] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2606 : upsilonUpperTerm 100000000 2606 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2607 : upsilonUpperTerm 100000000 2607 = 246153847 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2608 : upsilonUpperTerm 100000000 2608 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2609 : upsilonUpperTerm 100000000 2609 = 100076688 := by
      rw [upsilonUpperTerm_of_factors _ _ [2609] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2610 : upsilonUpperTerm 100000000 2610 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2611 : upsilonUpperTerm 100000000 2611 = 134050180 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,373] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2612 : upsilonUpperTerm 100000000 2612 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2613 : upsilonUpperTerm 100000000 2613 = 240404041 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2614 : upsilonUpperTerm 100000000 2614 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2615 : upsilonUpperTerm 100000000 2615 = 150574713 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,523] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2616 : upsilonUpperTerm 100000000 2616 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2617 : upsilonUpperTerm 100000000 2617 = 100076453 := by
      rw [upsilonUpperTerm_of_factors _ _ [2617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2618 : upsilonUpperTerm 100000000 2618 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2619 : upsilonUpperTerm 100000000 2619 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2620 : upsilonUpperTerm 100000000 2620 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2621 : upsilonUpperTerm 100000000 2621 = 100076336 := by
      rw [upsilonUpperTerm_of_factors _ _ [2621] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2622 : upsilonUpperTerm 100000000 2622 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2623 : upsilonUpperTerm 100000000 2623 = 108253969 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2624 : upsilonUpperTerm 100000000 2624 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2592 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2592 1 = 100077161 := upsilonUpperBlock_step b0 h2593
    have b2 : upsilonUpperBlock 100000000 2592 2 = 100077161 := upsilonUpperBlock_step b1 h2594
    have b3 : upsilonUpperBlock 100000000 2592 3 = 403565534 := upsilonUpperBlock_step b2 h2595
    have b4 : upsilonUpperBlock 100000000 2592 4 = 403565534 := upsilonUpperBlock_step b3 h2596
    have b5 : upsilonUpperBlock 100000000 2592 5 = 403565534 := upsilonUpperBlock_step b4 h2597
    have b6 : upsilonUpperBlock 100000000 2592 6 = 403565534 := upsilonUpperBlock_step b5 h2598
    have b7 : upsilonUpperBlock 100000000 2592 7 = 514604496 := upsilonUpperBlock_step b6 h2599
    have b8 : upsilonUpperBlock 100000000 2592 8 = 514604496 := upsilonUpperBlock_step b7 h2600
    have b9 : upsilonUpperBlock 100000000 2592 9 = 514604496 := upsilonUpperBlock_step b8 h2601
    have b10 : upsilonUpperBlock 100000000 2592 10 = 514604496 := upsilonUpperBlock_step b9 h2602
    have b11 : upsilonUpperBlock 100000000 2592 11 = 627349595 := upsilonUpperBlock_step b10 h2603
    have b12 : upsilonUpperBlock 100000000 2592 12 = 627349595 := upsilonUpperBlock_step b11 h2604
    have b13 : upsilonUpperBlock 100000000 2592 13 = 777926519 := upsilonUpperBlock_step b12 h2605
    have b14 : upsilonUpperBlock 100000000 2592 14 = 777926519 := upsilonUpperBlock_step b13 h2606
    have b15 : upsilonUpperBlock 100000000 2592 15 = 1024080366 := upsilonUpperBlock_step b14 h2607
    have b16 : upsilonUpperBlock 100000000 2592 16 = 1024080366 := upsilonUpperBlock_step b15 h2608
    have b17 : upsilonUpperBlock 100000000 2592 17 = 1124157054 := upsilonUpperBlock_step b16 h2609
    have b18 : upsilonUpperBlock 100000000 2592 18 = 1124157054 := upsilonUpperBlock_step b17 h2610
    have b19 : upsilonUpperBlock 100000000 2592 19 = 1258207234 := upsilonUpperBlock_step b18 h2611
    have b20 : upsilonUpperBlock 100000000 2592 20 = 1258207234 := upsilonUpperBlock_step b19 h2612
    have b21 : upsilonUpperBlock 100000000 2592 21 = 1498611275 := upsilonUpperBlock_step b20 h2613
    have b22 : upsilonUpperBlock 100000000 2592 22 = 1498611275 := upsilonUpperBlock_step b21 h2614
    have b23 : upsilonUpperBlock 100000000 2592 23 = 1649185988 := upsilonUpperBlock_step b22 h2615
    have b24 : upsilonUpperBlock 100000000 2592 24 = 1649185988 := upsilonUpperBlock_step b23 h2616
    have b25 : upsilonUpperBlock 100000000 2592 25 = 1749262441 := upsilonUpperBlock_step b24 h2617
    have b26 : upsilonUpperBlock 100000000 2592 26 = 1749262441 := upsilonUpperBlock_step b25 h2618
    have b27 : upsilonUpperBlock 100000000 2592 27 = 1749262441 := upsilonUpperBlock_step b26 h2619
    have b28 : upsilonUpperBlock 100000000 2592 28 = 1749262441 := upsilonUpperBlock_step b27 h2620
    have b29 : upsilonUpperBlock 100000000 2592 29 = 1849338777 := upsilonUpperBlock_step b28 h2621
    have b30 : upsilonUpperBlock 100000000 2592 30 = 1849338777 := upsilonUpperBlock_step b29 h2622
    have b31 : upsilonUpperBlock 100000000 2592 31 = 1957592746 := upsilonUpperBlock_step b30 h2623
    have b32 : upsilonUpperBlock 100000000 2592 32 = 1957592746 := upsilonUpperBlock_step b31 h2624
    exact b32
  ·
    have h2625 : upsilonUpperTerm 100000000 2625 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2626 : upsilonUpperTerm 100000000 2626 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2627 : upsilonUpperTerm 100000000 2627 = 108571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2628 : upsilonUpperTerm 100000000 2628 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2629 : upsilonUpperTerm 100000000 2629 = 121008404 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2630 : upsilonUpperTerm 100000000 2630 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2631 : upsilonUpperTerm 100000000 2631 = 200456622 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,877] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2632 : upsilonUpperTerm 100000000 2632 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2633 : upsilonUpperTerm 100000000 2633 = 100075988 := by
      rw [upsilonUpperTerm_of_factors _ _ [2633] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2634 : upsilonUpperTerm 100000000 2634 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2635 : upsilonUpperTerm 100000000 2635 = 180000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2636 : upsilonUpperTerm 100000000 2636 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2637 : upsilonUpperTerm 100000000 2637 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2638 : upsilonUpperTerm 100000000 2638 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2639 : upsilonUpperTerm 100000000 2639 = 166666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2640 : upsilonUpperTerm 100000000 2640 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2641 : upsilonUpperTerm 100000000 2641 = 112721418 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2642 : upsilonUpperTerm 100000000 2642 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2643 : upsilonUpperTerm 100000000 2643 = 200454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,881] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2644 : upsilonUpperTerm 100000000 2644 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2645 : upsilonUpperTerm 100000000 2645 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,23,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2646 : upsilonUpperTerm 100000000 2646 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2647 : upsilonUpperTerm 100000000 2647 = 100075586 := by
      rw [upsilonUpperTerm_of_factors _ _ [2647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2648 : upsilonUpperTerm 100000000 2648 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2649 : upsilonUpperTerm 100000000 2649 = 200453515 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,883] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2650 : upsilonUpperTerm 100000000 2650 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2651 : upsilonUpperTerm 100000000 2651 = 121000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2652 : upsilonUpperTerm 100000000 2652 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2653 : upsilonUpperTerm 100000000 2653 = 134038801 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,379] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2654 : upsilonUpperTerm 100000000 2654 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2655 : upsilonUpperTerm 100000000 2655 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2656 : upsilonUpperTerm 100000000 2656 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2624 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2624 1 = 0 := upsilonUpperBlock_step b0 h2625
    have b2 : upsilonUpperBlock 100000000 2624 2 = 0 := upsilonUpperBlock_step b1 h2626
    have b3 : upsilonUpperBlock 100000000 2624 3 = 108571429 := upsilonUpperBlock_step b2 h2627
    have b4 : upsilonUpperBlock 100000000 2624 4 = 108571429 := upsilonUpperBlock_step b3 h2628
    have b5 : upsilonUpperBlock 100000000 2624 5 = 229579833 := upsilonUpperBlock_step b4 h2629
    have b6 : upsilonUpperBlock 100000000 2624 6 = 229579833 := upsilonUpperBlock_step b5 h2630
    have b7 : upsilonUpperBlock 100000000 2624 7 = 430036455 := upsilonUpperBlock_step b6 h2631
    have b8 : upsilonUpperBlock 100000000 2624 8 = 430036455 := upsilonUpperBlock_step b7 h2632
    have b9 : upsilonUpperBlock 100000000 2624 9 = 530112443 := upsilonUpperBlock_step b8 h2633
    have b10 : upsilonUpperBlock 100000000 2624 10 = 530112443 := upsilonUpperBlock_step b9 h2634
    have b11 : upsilonUpperBlock 100000000 2624 11 = 710112444 := upsilonUpperBlock_step b10 h2635
    have b12 : upsilonUpperBlock 100000000 2624 12 = 710112444 := upsilonUpperBlock_step b11 h2636
    have b13 : upsilonUpperBlock 100000000 2624 13 = 710112444 := upsilonUpperBlock_step b12 h2637
    have b14 : upsilonUpperBlock 100000000 2624 14 = 710112444 := upsilonUpperBlock_step b13 h2638
    have b15 : upsilonUpperBlock 100000000 2624 15 = 876779111 := upsilonUpperBlock_step b14 h2639
    have b16 : upsilonUpperBlock 100000000 2624 16 = 876779111 := upsilonUpperBlock_step b15 h2640
    have b17 : upsilonUpperBlock 100000000 2624 17 = 989500529 := upsilonUpperBlock_step b16 h2641
    have b18 : upsilonUpperBlock 100000000 2624 18 = 989500529 := upsilonUpperBlock_step b17 h2642
    have b19 : upsilonUpperBlock 100000000 2624 19 = 1189955075 := upsilonUpperBlock_step b18 h2643
    have b20 : upsilonUpperBlock 100000000 2624 20 = 1189955075 := upsilonUpperBlock_step b19 h2644
    have b21 : upsilonUpperBlock 100000000 2624 21 = 1189955075 := upsilonUpperBlock_step b20 h2645
    have b22 : upsilonUpperBlock 100000000 2624 22 = 1189955075 := upsilonUpperBlock_step b21 h2646
    have b23 : upsilonUpperBlock 100000000 2624 23 = 1290030661 := upsilonUpperBlock_step b22 h2647
    have b24 : upsilonUpperBlock 100000000 2624 24 = 1290030661 := upsilonUpperBlock_step b23 h2648
    have b25 : upsilonUpperBlock 100000000 2624 25 = 1490484176 := upsilonUpperBlock_step b24 h2649
    have b26 : upsilonUpperBlock 100000000 2624 26 = 1490484176 := upsilonUpperBlock_step b25 h2650
    have b27 : upsilonUpperBlock 100000000 2624 27 = 1611484177 := upsilonUpperBlock_step b26 h2651
    have b28 : upsilonUpperBlock 100000000 2624 28 = 1611484177 := upsilonUpperBlock_step b27 h2652
    have b29 : upsilonUpperBlock 100000000 2624 29 = 1745522978 := upsilonUpperBlock_step b28 h2653
    have b30 : upsilonUpperBlock 100000000 2624 30 = 1745522978 := upsilonUpperBlock_step b29 h2654
    have b31 : upsilonUpperBlock 100000000 2624 31 = 1745522978 := upsilonUpperBlock_step b30 h2655
    have b32 : upsilonUpperBlock 100000000 2624 32 = 1745522978 := upsilonUpperBlock_step b31 h2656
    exact b32
  ·
    have h2657 : upsilonUpperTerm 100000000 2657 = 100075302 := by
      rw [upsilonUpperTerm_of_factors _ _ [2657] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2658 : upsilonUpperTerm 100000000 2658 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2659 : upsilonUpperTerm 100000000 2659 = 100075245 := by
      rw [upsilonUpperTerm_of_factors _ _ [2659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2660 : upsilonUpperTerm 100000000 2660 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2661 : upsilonUpperTerm 100000000 2661 = 200451468 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,887] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2662 : upsilonUpperTerm 100000000 2662 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2663 : upsilonUpperTerm 100000000 2663 = 100075132 := by
      rw [upsilonUpperTerm_of_factors _ _ [2663] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2664 : upsilonUpperTerm 100000000 2664 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2665 : upsilonUpperTerm 100000000 2665 = 183750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2666 : upsilonUpperTerm 100000000 2666 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2667 : upsilonUpperTerm 100000000 2667 = 270899471 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2668 : upsilonUpperTerm 100000000 2668 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2669 : upsilonUpperTerm 100000000 2669 = 113942308 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2670 : upsilonUpperTerm 100000000 2670 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2671 : upsilonUpperTerm 100000000 2671 = 100074907 := by
      rw [upsilonUpperTerm_of_factors _ _ [2671] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2672 : upsilonUpperTerm 100000000 2672 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2673 : upsilonUpperTerm 100000000 2673 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2674 : upsilonUpperTerm 100000000 2674 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2675 : upsilonUpperTerm 100000000 2675 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2676 : upsilonUpperTerm 100000000 2676 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2677 : upsilonUpperTerm 100000000 2677 = 100074739 := by
      rw [upsilonUpperTerm_of_factors _ _ [2677] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2678 : upsilonUpperTerm 100000000 2678 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2679 : upsilonUpperTerm 100000000 2679 = 231884058 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2680 : upsilonUpperTerm 100000000 2680 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2681 : upsilonUpperTerm 100000000 2681 = 134031414 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,383] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2682 : upsilonUpperTerm 100000000 2682 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2683 : upsilonUpperTerm 100000000 2683 = 100074572 := by
      rw [upsilonUpperTerm_of_factors _ _ [2683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2684 : upsilonUpperTerm 100000000 2684 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2685 : upsilonUpperTerm 100000000 2685 = 303370787 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2686 : upsilonUpperTerm 100000000 2686 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2687 : upsilonUpperTerm 100000000 2687 = 100074461 := by
      rw [upsilonUpperTerm_of_factors _ _ [2687] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2688 : upsilonUpperTerm 100000000 2688 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2656 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2656 1 = 100075302 := upsilonUpperBlock_step b0 h2657
    have b2 : upsilonUpperBlock 100000000 2656 2 = 100075302 := upsilonUpperBlock_step b1 h2658
    have b3 : upsilonUpperBlock 100000000 2656 3 = 200150547 := upsilonUpperBlock_step b2 h2659
    have b4 : upsilonUpperBlock 100000000 2656 4 = 200150547 := upsilonUpperBlock_step b3 h2660
    have b5 : upsilonUpperBlock 100000000 2656 5 = 400602015 := upsilonUpperBlock_step b4 h2661
    have b6 : upsilonUpperBlock 100000000 2656 6 = 400602015 := upsilonUpperBlock_step b5 h2662
    have b7 : upsilonUpperBlock 100000000 2656 7 = 500677147 := upsilonUpperBlock_step b6 h2663
    have b8 : upsilonUpperBlock 100000000 2656 8 = 500677147 := upsilonUpperBlock_step b7 h2664
    have b9 : upsilonUpperBlock 100000000 2656 9 = 684427148 := upsilonUpperBlock_step b8 h2665
    have b10 : upsilonUpperBlock 100000000 2656 10 = 684427148 := upsilonUpperBlock_step b9 h2666
    have b11 : upsilonUpperBlock 100000000 2656 11 = 955326619 := upsilonUpperBlock_step b10 h2667
    have b12 : upsilonUpperBlock 100000000 2656 12 = 955326619 := upsilonUpperBlock_step b11 h2668
    have b13 : upsilonUpperBlock 100000000 2656 13 = 1069268927 := upsilonUpperBlock_step b12 h2669
    have b14 : upsilonUpperBlock 100000000 2656 14 = 1069268927 := upsilonUpperBlock_step b13 h2670
    have b15 : upsilonUpperBlock 100000000 2656 15 = 1169343834 := upsilonUpperBlock_step b14 h2671
    have b16 : upsilonUpperBlock 100000000 2656 16 = 1169343834 := upsilonUpperBlock_step b15 h2672
    have b17 : upsilonUpperBlock 100000000 2656 17 = 1169343834 := upsilonUpperBlock_step b16 h2673
    have b18 : upsilonUpperBlock 100000000 2656 18 = 1169343834 := upsilonUpperBlock_step b17 h2674
    have b19 : upsilonUpperBlock 100000000 2656 19 = 1169343834 := upsilonUpperBlock_step b18 h2675
    have b20 : upsilonUpperBlock 100000000 2656 20 = 1169343834 := upsilonUpperBlock_step b19 h2676
    have b21 : upsilonUpperBlock 100000000 2656 21 = 1269418573 := upsilonUpperBlock_step b20 h2677
    have b22 : upsilonUpperBlock 100000000 2656 22 = 1269418573 := upsilonUpperBlock_step b21 h2678
    have b23 : upsilonUpperBlock 100000000 2656 23 = 1501302631 := upsilonUpperBlock_step b22 h2679
    have b24 : upsilonUpperBlock 100000000 2656 24 = 1501302631 := upsilonUpperBlock_step b23 h2680
    have b25 : upsilonUpperBlock 100000000 2656 25 = 1635334045 := upsilonUpperBlock_step b24 h2681
    have b26 : upsilonUpperBlock 100000000 2656 26 = 1635334045 := upsilonUpperBlock_step b25 h2682
    have b27 : upsilonUpperBlock 100000000 2656 27 = 1735408617 := upsilonUpperBlock_step b26 h2683
    have b28 : upsilonUpperBlock 100000000 2656 28 = 1735408617 := upsilonUpperBlock_step b27 h2684
    have b29 : upsilonUpperBlock 100000000 2656 29 = 2038779404 := upsilonUpperBlock_step b28 h2685
    have b30 : upsilonUpperBlock 100000000 2656 30 = 2038779404 := upsilonUpperBlock_step b29 h2686
    have b31 : upsilonUpperBlock 100000000 2656 31 = 2138853865 := upsilonUpperBlock_step b30 h2687
    have b32 : upsilonUpperBlock 100000000 2656 32 = 2138853865 := upsilonUpperBlock_step b31 h2688
    exact b32
  ·
    have h2689 : upsilonUpperTerm 100000000 2689 = 100074405 := by
      rw [upsilonUpperTerm_of_factors _ _ [2689] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2690 : upsilonUpperTerm 100000000 2690 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2691 : upsilonUpperTerm 100000000 2691 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2692 : upsilonUpperTerm 100000000 2692 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2693 : upsilonUpperTerm 100000000 2693 = 100074295 := by
      rw [upsilonUpperTerm_of_factors _ _ [2693] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2694 : upsilonUpperTerm 100000000 2694 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2695 : upsilonUpperTerm 100000000 2695 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2696 : upsilonUpperTerm 100000000 2696 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2697 : upsilonUpperTerm 100000000 2697 = 228571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,29,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2698 : upsilonUpperTerm 100000000 2698 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2699 : upsilonUpperTerm 100000000 2699 = 100074129 := by
      rw [upsilonUpperTerm_of_factors _ _ [2699] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2700 : upsilonUpperTerm 100000000 2700 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2701 : upsilonUpperTerm 100000000 2701 = 108487655 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2702 : upsilonUpperTerm 100000000 2702 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2703 : upsilonUpperTerm 100000000 2703 = 233653847 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2704 : upsilonUpperTerm 100000000 2704 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2705 : upsilonUpperTerm 100000000 2705 = 150555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,541] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2706 : upsilonUpperTerm 100000000 2706 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2707 : upsilonUpperTerm 100000000 2707 = 100073910 := by
      rw [upsilonUpperTerm_of_factors _ _ [2707] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2708 : upsilonUpperTerm 100000000 2708 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2709 : upsilonUpperTerm 100000000 2709 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2710 : upsilonUpperTerm 100000000 2710 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2711 : upsilonUpperTerm 100000000 2711 = 100073801 := by
      rw [upsilonUpperTerm_of_factors _ _ [2711] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2712 : upsilonUpperTerm 100000000 2712 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2713 : upsilonUpperTerm 100000000 2713 = 100073747 := by
      rw [upsilonUpperTerm_of_factors _ _ [2713] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2714 : upsilonUpperTerm 100000000 2714 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2715 : upsilonUpperTerm 100000000 2715 = 303333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2716 : upsilonUpperTerm 100000000 2716 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2717 : upsilonUpperTerm 100000000 2717 = 155555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2718 : upsilonUpperTerm 100000000 2718 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2719 : upsilonUpperTerm 100000000 2719 = 100073584 := by
      rw [upsilonUpperTerm_of_factors _ _ [2719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2720 : upsilonUpperTerm 100000000 2720 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2688 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2688 1 = 100074405 := upsilonUpperBlock_step b0 h2689
    have b2 : upsilonUpperBlock 100000000 2688 2 = 100074405 := upsilonUpperBlock_step b1 h2690
    have b3 : upsilonUpperBlock 100000000 2688 3 = 100074405 := upsilonUpperBlock_step b2 h2691
    have b4 : upsilonUpperBlock 100000000 2688 4 = 100074405 := upsilonUpperBlock_step b3 h2692
    have b5 : upsilonUpperBlock 100000000 2688 5 = 200148700 := upsilonUpperBlock_step b4 h2693
    have b6 : upsilonUpperBlock 100000000 2688 6 = 200148700 := upsilonUpperBlock_step b5 h2694
    have b7 : upsilonUpperBlock 100000000 2688 7 = 200148700 := upsilonUpperBlock_step b6 h2695
    have b8 : upsilonUpperBlock 100000000 2688 8 = 200148700 := upsilonUpperBlock_step b7 h2696
    have b9 : upsilonUpperBlock 100000000 2688 9 = 428720129 := upsilonUpperBlock_step b8 h2697
    have b10 : upsilonUpperBlock 100000000 2688 10 = 428720129 := upsilonUpperBlock_step b9 h2698
    have b11 : upsilonUpperBlock 100000000 2688 11 = 528794258 := upsilonUpperBlock_step b10 h2699
    have b12 : upsilonUpperBlock 100000000 2688 12 = 528794258 := upsilonUpperBlock_step b11 h2700
    have b13 : upsilonUpperBlock 100000000 2688 13 = 637281913 := upsilonUpperBlock_step b12 h2701
    have b14 : upsilonUpperBlock 100000000 2688 14 = 637281913 := upsilonUpperBlock_step b13 h2702
    have b15 : upsilonUpperBlock 100000000 2688 15 = 870935760 := upsilonUpperBlock_step b14 h2703
    have b16 : upsilonUpperBlock 100000000 2688 16 = 870935760 := upsilonUpperBlock_step b15 h2704
    have b17 : upsilonUpperBlock 100000000 2688 17 = 1021491316 := upsilonUpperBlock_step b16 h2705
    have b18 : upsilonUpperBlock 100000000 2688 18 = 1021491316 := upsilonUpperBlock_step b17 h2706
    have b19 : upsilonUpperBlock 100000000 2688 19 = 1121565226 := upsilonUpperBlock_step b18 h2707
    have b20 : upsilonUpperBlock 100000000 2688 20 = 1121565226 := upsilonUpperBlock_step b19 h2708
    have b21 : upsilonUpperBlock 100000000 2688 21 = 1121565226 := upsilonUpperBlock_step b20 h2709
    have b22 : upsilonUpperBlock 100000000 2688 22 = 1121565226 := upsilonUpperBlock_step b21 h2710
    have b23 : upsilonUpperBlock 100000000 2688 23 = 1221639027 := upsilonUpperBlock_step b22 h2711
    have b24 : upsilonUpperBlock 100000000 2688 24 = 1221639027 := upsilonUpperBlock_step b23 h2712
    have b25 : upsilonUpperBlock 100000000 2688 25 = 1321712774 := upsilonUpperBlock_step b24 h2713
    have b26 : upsilonUpperBlock 100000000 2688 26 = 1321712774 := upsilonUpperBlock_step b25 h2714
    have b27 : upsilonUpperBlock 100000000 2688 27 = 1625046108 := upsilonUpperBlock_step b26 h2715
    have b28 : upsilonUpperBlock 100000000 2688 28 = 1625046108 := upsilonUpperBlock_step b27 h2716
    have b29 : upsilonUpperBlock 100000000 2688 29 = 1780601664 := upsilonUpperBlock_step b28 h2717
    have b30 : upsilonUpperBlock 100000000 2688 30 = 1780601664 := upsilonUpperBlock_step b29 h2718
    have b31 : upsilonUpperBlock 100000000 2688 31 = 1880675248 := upsilonUpperBlock_step b30 h2719
    have b32 : upsilonUpperBlock 100000000 2688 32 = 1880675248 := upsilonUpperBlock_step b31 h2720
    exact b32
  ·
    have h2721 : upsilonUpperTerm 100000000 2721 = 200441502 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,907] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2722 : upsilonUpperTerm 100000000 2722 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2723 : upsilonUpperTerm 100000000 2723 = 134020619 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,389] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2724 : upsilonUpperTerm 100000000 2724 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2725 : upsilonUpperTerm 100000000 2725 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2726 : upsilonUpperTerm 100000000 2726 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2727 : upsilonUpperTerm 100000000 2727 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2728 : upsilonUpperTerm 100000000 2728 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2729 : upsilonUpperTerm 100000000 2729 = 100073314 := by
      rw [upsilonUpperTerm_of_factors _ _ [2729] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2730 : upsilonUpperTerm 100000000 2730 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2731 : upsilonUpperTerm 100000000 2731 = 100073261 := by
      rw [upsilonUpperTerm_of_factors _ _ [2731] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2732 : upsilonUpperTerm 100000000 2732 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2733 : upsilonUpperTerm 100000000 2733 = 200439561 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,911] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2734 : upsilonUpperTerm 100000000 2734 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2735 : upsilonUpperTerm 100000000 2735 = 150549451 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,547] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2736 : upsilonUpperTerm 100000000 2736 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2737 : upsilonUpperTerm 100000000 2737 = 163636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2738 : upsilonUpperTerm 100000000 2738 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2739 : upsilonUpperTerm 100000000 2739 = 245853659 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2740 : upsilonUpperTerm 100000000 2740 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2741 : upsilonUpperTerm 100000000 2741 = 100072993 := by
      rw [upsilonUpperTerm_of_factors _ _ [2741] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2742 : upsilonUpperTerm 100000000 2742 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2743 : upsilonUpperTerm 100000000 2743 = 117777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2744 : upsilonUpperTerm 100000000 2744 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2745 : upsilonUpperTerm 100000000 2745 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2746 : upsilonUpperTerm 100000000 2746 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2747 : upsilonUpperTerm 100000000 2747 = 108181819 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2748 : upsilonUpperTerm 100000000 2748 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2749 : upsilonUpperTerm 100000000 2749 = 100072781 := by
      rw [upsilonUpperTerm_of_factors _ _ [2749] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2750 : upsilonUpperTerm 100000000 2750 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2751 : upsilonUpperTerm 100000000 2751 = 270769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2752 : upsilonUpperTerm 100000000 2752 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2720 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2720 1 = 200441502 := upsilonUpperBlock_step b0 h2721
    have b2 : upsilonUpperBlock 100000000 2720 2 = 200441502 := upsilonUpperBlock_step b1 h2722
    have b3 : upsilonUpperBlock 100000000 2720 3 = 334462121 := upsilonUpperBlock_step b2 h2723
    have b4 : upsilonUpperBlock 100000000 2720 4 = 334462121 := upsilonUpperBlock_step b3 h2724
    have b5 : upsilonUpperBlock 100000000 2720 5 = 334462121 := upsilonUpperBlock_step b4 h2725
    have b6 : upsilonUpperBlock 100000000 2720 6 = 334462121 := upsilonUpperBlock_step b5 h2726
    have b7 : upsilonUpperBlock 100000000 2720 7 = 334462121 := upsilonUpperBlock_step b6 h2727
    have b8 : upsilonUpperBlock 100000000 2720 8 = 334462121 := upsilonUpperBlock_step b7 h2728
    have b9 : upsilonUpperBlock 100000000 2720 9 = 434535435 := upsilonUpperBlock_step b8 h2729
    have b10 : upsilonUpperBlock 100000000 2720 10 = 434535435 := upsilonUpperBlock_step b9 h2730
    have b11 : upsilonUpperBlock 100000000 2720 11 = 534608696 := upsilonUpperBlock_step b10 h2731
    have b12 : upsilonUpperBlock 100000000 2720 12 = 534608696 := upsilonUpperBlock_step b11 h2732
    have b13 : upsilonUpperBlock 100000000 2720 13 = 735048257 := upsilonUpperBlock_step b12 h2733
    have b14 : upsilonUpperBlock 100000000 2720 14 = 735048257 := upsilonUpperBlock_step b13 h2734
    have b15 : upsilonUpperBlock 100000000 2720 15 = 885597708 := upsilonUpperBlock_step b14 h2735
    have b16 : upsilonUpperBlock 100000000 2720 16 = 885597708 := upsilonUpperBlock_step b15 h2736
    have b17 : upsilonUpperBlock 100000000 2720 17 = 1049234072 := upsilonUpperBlock_step b16 h2737
    have b18 : upsilonUpperBlock 100000000 2720 18 = 1049234072 := upsilonUpperBlock_step b17 h2738
    have b19 : upsilonUpperBlock 100000000 2720 19 = 1295087731 := upsilonUpperBlock_step b18 h2739
    have b20 : upsilonUpperBlock 100000000 2720 20 = 1295087731 := upsilonUpperBlock_step b19 h2740
    have b21 : upsilonUpperBlock 100000000 2720 21 = 1395160724 := upsilonUpperBlock_step b20 h2741
    have b22 : upsilonUpperBlock 100000000 2720 22 = 1395160724 := upsilonUpperBlock_step b21 h2742
    have b23 : upsilonUpperBlock 100000000 2720 23 = 1512938502 := upsilonUpperBlock_step b22 h2743
    have b24 : upsilonUpperBlock 100000000 2720 24 = 1512938502 := upsilonUpperBlock_step b23 h2744
    have b25 : upsilonUpperBlock 100000000 2720 25 = 1512938502 := upsilonUpperBlock_step b24 h2745
    have b26 : upsilonUpperBlock 100000000 2720 26 = 1512938502 := upsilonUpperBlock_step b25 h2746
    have b27 : upsilonUpperBlock 100000000 2720 27 = 1621120321 := upsilonUpperBlock_step b26 h2747
    have b28 : upsilonUpperBlock 100000000 2720 28 = 1621120321 := upsilonUpperBlock_step b27 h2748
    have b29 : upsilonUpperBlock 100000000 2720 29 = 1721193102 := upsilonUpperBlock_step b28 h2749
    have b30 : upsilonUpperBlock 100000000 2720 30 = 1721193102 := upsilonUpperBlock_step b29 h2750
    have b31 : upsilonUpperBlock 100000000 2720 31 = 1991962333 := upsilonUpperBlock_step b30 h2751
    have b32 : upsilonUpperBlock 100000000 2720 32 = 1991962333 := upsilonUpperBlock_step b31 h2752
    exact b32
  ·
    have h2753 : upsilonUpperTerm 100000000 2753 = 100072675 := by
      rw [upsilonUpperTerm_of_factors _ _ [2753] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2754 : upsilonUpperTerm 100000000 2754 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2755 : upsilonUpperTerm 100000000 2755 = 178571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2756 : upsilonUpperTerm 100000000 2756 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2757 : upsilonUpperTerm 100000000 2757 = 200435730 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,919] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2758 : upsilonUpperTerm 100000000 2758 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2759 : upsilonUpperTerm 100000000 2759 = 109090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2760 : upsilonUpperTerm 100000000 2760 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2761 : upsilonUpperTerm 100000000 2761 = 120960001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2762 : upsilonUpperTerm 100000000 2762 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2763 : upsilonUpperTerm 100000000 2763 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2764 : upsilonUpperTerm 100000000 2764 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2765 : upsilonUpperTerm 100000000 2765 = 205128206 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2766 : upsilonUpperTerm 100000000 2766 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2767 : upsilonUpperTerm 100000000 2767 = 100072307 := by
      rw [upsilonUpperTerm_of_factors _ _ [2767] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2768 : upsilonUpperTerm 100000000 2768 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2769 : upsilonUpperTerm 100000000 2769 = 240000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2770 : upsilonUpperTerm 100000000 2770 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2771 : upsilonUpperTerm 100000000 2771 = 113888889 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2772 : upsilonUpperTerm 100000000 2772 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2773 : upsilonUpperTerm 100000000 2773 = 107946027 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2774 : upsilonUpperTerm 100000000 2774 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2775 : upsilonUpperTerm 100000000 2775 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2776 : upsilonUpperTerm 100000000 2776 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2777 : upsilonUpperTerm 100000000 2777 = 100072047 := by
      rw [upsilonUpperTerm_of_factors _ _ [2777] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2778 : upsilonUpperTerm 100000000 2778 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2779 : upsilonUpperTerm 100000000 2779 = 134006735 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,397] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2780 : upsilonUpperTerm 100000000 2780 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2781 : upsilonUpperTerm 100000000 2781 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2782 : upsilonUpperTerm 100000000 2782 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2783 : upsilonUpperTerm 100000000 2783 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2784 : upsilonUpperTerm 100000000 2784 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2752 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2752 1 = 100072675 := upsilonUpperBlock_step b0 h2753
    have b2 : upsilonUpperBlock 100000000 2752 2 = 100072675 := upsilonUpperBlock_step b1 h2754
    have b3 : upsilonUpperBlock 100000000 2752 3 = 278644104 := upsilonUpperBlock_step b2 h2755
    have b4 : upsilonUpperBlock 100000000 2752 4 = 278644104 := upsilonUpperBlock_step b3 h2756
    have b5 : upsilonUpperBlock 100000000 2752 5 = 479079834 := upsilonUpperBlock_step b4 h2757
    have b6 : upsilonUpperBlock 100000000 2752 6 = 479079834 := upsilonUpperBlock_step b5 h2758
    have b7 : upsilonUpperBlock 100000000 2752 7 = 588170744 := upsilonUpperBlock_step b6 h2759
    have b8 : upsilonUpperBlock 100000000 2752 8 = 588170744 := upsilonUpperBlock_step b7 h2760
    have b9 : upsilonUpperBlock 100000000 2752 9 = 709130745 := upsilonUpperBlock_step b8 h2761
    have b10 : upsilonUpperBlock 100000000 2752 10 = 709130745 := upsilonUpperBlock_step b9 h2762
    have b11 : upsilonUpperBlock 100000000 2752 11 = 709130745 := upsilonUpperBlock_step b10 h2763
    have b12 : upsilonUpperBlock 100000000 2752 12 = 709130745 := upsilonUpperBlock_step b11 h2764
    have b13 : upsilonUpperBlock 100000000 2752 13 = 914258951 := upsilonUpperBlock_step b12 h2765
    have b14 : upsilonUpperBlock 100000000 2752 14 = 914258951 := upsilonUpperBlock_step b13 h2766
    have b15 : upsilonUpperBlock 100000000 2752 15 = 1014331258 := upsilonUpperBlock_step b14 h2767
    have b16 : upsilonUpperBlock 100000000 2752 16 = 1014331258 := upsilonUpperBlock_step b15 h2768
    have b17 : upsilonUpperBlock 100000000 2752 17 = 1254331259 := upsilonUpperBlock_step b16 h2769
    have b18 : upsilonUpperBlock 100000000 2752 18 = 1254331259 := upsilonUpperBlock_step b17 h2770
    have b19 : upsilonUpperBlock 100000000 2752 19 = 1368220148 := upsilonUpperBlock_step b18 h2771
    have b20 : upsilonUpperBlock 100000000 2752 20 = 1368220148 := upsilonUpperBlock_step b19 h2772
    have b21 : upsilonUpperBlock 100000000 2752 21 = 1476166175 := upsilonUpperBlock_step b20 h2773
    have b22 : upsilonUpperBlock 100000000 2752 22 = 1476166175 := upsilonUpperBlock_step b21 h2774
    have b23 : upsilonUpperBlock 100000000 2752 23 = 1476166175 := upsilonUpperBlock_step b22 h2775
    have b24 : upsilonUpperBlock 100000000 2752 24 = 1476166175 := upsilonUpperBlock_step b23 h2776
    have b25 : upsilonUpperBlock 100000000 2752 25 = 1576238222 := upsilonUpperBlock_step b24 h2777
    have b26 : upsilonUpperBlock 100000000 2752 26 = 1576238222 := upsilonUpperBlock_step b25 h2778
    have b27 : upsilonUpperBlock 100000000 2752 27 = 1710244957 := upsilonUpperBlock_step b26 h2779
    have b28 : upsilonUpperBlock 100000000 2752 28 = 1710244957 := upsilonUpperBlock_step b27 h2780
    have b29 : upsilonUpperBlock 100000000 2752 29 = 1710244957 := upsilonUpperBlock_step b28 h2781
    have b30 : upsilonUpperBlock 100000000 2752 30 = 1710244957 := upsilonUpperBlock_step b29 h2782
    have b31 : upsilonUpperBlock 100000000 2752 31 = 1710244957 := upsilonUpperBlock_step b30 h2783
    have b32 : upsilonUpperBlock 100000000 2752 32 = 1710244957 := upsilonUpperBlock_step b31 h2784
    exact b32
  ·
    have h2785 : upsilonUpperTerm 100000000 2785 = 150539569 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,557] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2786 : upsilonUpperTerm 100000000 2786 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2787 : upsilonUpperTerm 100000000 2787 = 200431035 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,929] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2788 : upsilonUpperTerm 100000000 2788 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2789 : upsilonUpperTerm 100000000 2789 = 100071737 := by
      rw [upsilonUpperTerm_of_factors _ _ [2789] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2790 : upsilonUpperTerm 100000000 2790 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2791 : upsilonUpperTerm 100000000 2791 = 100071685 := by
      rw [upsilonUpperTerm_of_factors _ _ [2791] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2792 : upsilonUpperTerm 100000000 2792 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2793 : upsilonUpperTerm 100000000 2793 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2794 : upsilonUpperTerm 100000000 2794 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2795 : upsilonUpperTerm 100000000 2795 = 183333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2796 : upsilonUpperTerm 100000000 2796 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2797 : upsilonUpperTerm 100000000 2797 = 100071531 := by
      rw [upsilonUpperTerm_of_factors _ _ [2797] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2798 : upsilonUpperTerm 100000000 2798 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2799 : upsilonUpperTerm 100000000 2799 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2800 : upsilonUpperTerm 100000000 2800 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2801 : upsilonUpperTerm 100000000 2801 = 100071429 := by
      rw [upsilonUpperTerm_of_factors _ _ [2801] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2802 : upsilonUpperTerm 100000000 2802 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2803 : upsilonUpperTerm 100000000 2803 = 100071378 := by
      rw [upsilonUpperTerm_of_factors _ _ [2803] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2804 : upsilonUpperTerm 100000000 2804 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2805 : upsilonUpperTerm 100000000 2805 = 405000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2806 : upsilonUpperTerm 100000000 2806 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2807 : upsilonUpperTerm 100000000 2807 = 134000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,401] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2808 : upsilonUpperTerm 100000000 2808 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2809 : upsilonUpperTerm 100000000 2809 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [53,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2810 : upsilonUpperTerm 100000000 2810 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2811 : upsilonUpperTerm 100000000 2811 = 200427351 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,937] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2812 : upsilonUpperTerm 100000000 2812 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2813 : upsilonUpperTerm 100000000 2813 = 109375001 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2814 : upsilonUpperTerm 100000000 2814 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2815 : upsilonUpperTerm 100000000 2815 = 150533808 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,563] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2816 : upsilonUpperTerm 100000000 2816 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2784 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2784 1 = 150539569 := upsilonUpperBlock_step b0 h2785
    have b2 : upsilonUpperBlock 100000000 2784 2 = 150539569 := upsilonUpperBlock_step b1 h2786
    have b3 : upsilonUpperBlock 100000000 2784 3 = 350970604 := upsilonUpperBlock_step b2 h2787
    have b4 : upsilonUpperBlock 100000000 2784 4 = 350970604 := upsilonUpperBlock_step b3 h2788
    have b5 : upsilonUpperBlock 100000000 2784 5 = 451042341 := upsilonUpperBlock_step b4 h2789
    have b6 : upsilonUpperBlock 100000000 2784 6 = 451042341 := upsilonUpperBlock_step b5 h2790
    have b7 : upsilonUpperBlock 100000000 2784 7 = 551114026 := upsilonUpperBlock_step b6 h2791
    have b8 : upsilonUpperBlock 100000000 2784 8 = 551114026 := upsilonUpperBlock_step b7 h2792
    have b9 : upsilonUpperBlock 100000000 2784 9 = 551114026 := upsilonUpperBlock_step b8 h2793
    have b10 : upsilonUpperBlock 100000000 2784 10 = 551114026 := upsilonUpperBlock_step b9 h2794
    have b11 : upsilonUpperBlock 100000000 2784 11 = 734447360 := upsilonUpperBlock_step b10 h2795
    have b12 : upsilonUpperBlock 100000000 2784 12 = 734447360 := upsilonUpperBlock_step b11 h2796
    have b13 : upsilonUpperBlock 100000000 2784 13 = 834518891 := upsilonUpperBlock_step b12 h2797
    have b14 : upsilonUpperBlock 100000000 2784 14 = 834518891 := upsilonUpperBlock_step b13 h2798
    have b15 : upsilonUpperBlock 100000000 2784 15 = 834518891 := upsilonUpperBlock_step b14 h2799
    have b16 : upsilonUpperBlock 100000000 2784 16 = 834518891 := upsilonUpperBlock_step b15 h2800
    have b17 : upsilonUpperBlock 100000000 2784 17 = 934590320 := upsilonUpperBlock_step b16 h2801
    have b18 : upsilonUpperBlock 100000000 2784 18 = 934590320 := upsilonUpperBlock_step b17 h2802
    have b19 : upsilonUpperBlock 100000000 2784 19 = 1034661698 := upsilonUpperBlock_step b18 h2803
    have b20 : upsilonUpperBlock 100000000 2784 20 = 1034661698 := upsilonUpperBlock_step b19 h2804
    have b21 : upsilonUpperBlock 100000000 2784 21 = 1439661699 := upsilonUpperBlock_step b20 h2805
    have b22 : upsilonUpperBlock 100000000 2784 22 = 1439661699 := upsilonUpperBlock_step b21 h2806
    have b23 : upsilonUpperBlock 100000000 2784 23 = 1573661700 := upsilonUpperBlock_step b22 h2807
    have b24 : upsilonUpperBlock 100000000 2784 24 = 1573661700 := upsilonUpperBlock_step b23 h2808
    have b25 : upsilonUpperBlock 100000000 2784 25 = 1573661700 := upsilonUpperBlock_step b24 h2809
    have b26 : upsilonUpperBlock 100000000 2784 26 = 1573661700 := upsilonUpperBlock_step b25 h2810
    have b27 : upsilonUpperBlock 100000000 2784 27 = 1774089051 := upsilonUpperBlock_step b26 h2811
    have b28 : upsilonUpperBlock 100000000 2784 28 = 1774089051 := upsilonUpperBlock_step b27 h2812
    have b29 : upsilonUpperBlock 100000000 2784 29 = 1883464052 := upsilonUpperBlock_step b28 h2813
    have b30 : upsilonUpperBlock 100000000 2784 30 = 1883464052 := upsilonUpperBlock_step b29 h2814
    have b31 : upsilonUpperBlock 100000000 2784 31 = 2033997860 := upsilonUpperBlock_step b30 h2815
    have b32 : upsilonUpperBlock 100000000 2784 32 = 2033997860 := upsilonUpperBlock_step b31 h2816
    exact b32

end Subcubic.UpsilonFinite
