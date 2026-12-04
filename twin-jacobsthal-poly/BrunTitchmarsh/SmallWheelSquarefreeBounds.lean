import BrunTitchmarsh.SmallWheelSquarefreeDensity

/-! Optimal squarefree error coefficients for wheels 2, 6 and 30.
Generated integer witnesses are kernel checked and joined to analytic tails. -/
namespace BrunTitchmarsh
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem squarefree_2_block_000 :
    squarefreeJumpScan 2 100000 40528 40529 16 1 1 = true ∧
    squarefreePrefixAdvance 2 16 1 1 = 8 := by
  exact squarefreeStateScan_certificate (xs := [(2, 1), (3, 2), (4, 2), (5, 3), (6, 3), (7, 4), (8, 4), (9, 4), (10, 4), (11, 5), (12, 5), (13, 6), (14, 6), (15, 7), (16, 7), (17, 8)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_2_block_001 :
    squarefreeJumpScan 2 100000 40528 40529 16 17 8 = true ∧
    squarefreePrefixAdvance 2 16 17 8 = 14 := by
  exact squarefreeStateScan_certificate (xs := [(18, 8), (19, 9), (20, 9), (21, 10), (22, 10), (23, 11), (24, 11), (25, 11), (26, 11), (27, 11), (28, 11), (29, 12), (30, 12), (31, 13), (32, 13), (33, 14)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_2_block_002 :
    squarefreeJumpScan 2 100000 40528 40529 16 33 14 = true ∧
    squarefreePrefixAdvance 2 16 33 14 = 20 := by
  exact squarefreeStateScan_certificate (xs := [(34, 14), (35, 15), (36, 15), (37, 16), (38, 16), (39, 17), (40, 17), (41, 18), (42, 18), (43, 19), (44, 19), (45, 19), (46, 19), (47, 20), (48, 20), (49, 20)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_2_block_003 :
    squarefreeJumpScan 2 100000 40528 40529 15 49 20 = true ∧
    squarefreePrefixAdvance 2 15 49 20 = 26 := by
  exact squarefreeStateScan_certificate (xs := [(50, 20), (51, 21), (52, 21), (53, 22), (54, 22), (55, 23), (56, 23), (57, 24), (58, 24), (59, 25), (60, 25), (61, 26), (62, 26), (63, 26), (64, 26)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_2_linear_certificate :
    squarefreeJumpScan 2 100000 40528 40529 63 1 1 = true := by
  have h3 : squarefreeJumpScan 2 100000 40528 40529 15 49 20 = true :=
    squarefree_2_block_003.1
  have h2 : squarefreeJumpScan 2 100000 40528 40529 31 33 14 = true :=
    squarefreeJumpScan_append_exact (k := 16) (j := 15) (N := 31) (n' := 49) (by decide +kernel) (by decide +kernel) squarefree_2_block_002.1 squarefree_2_block_002.2 h3
  have h1 : squarefreeJumpScan 2 100000 40528 40529 47 17 8 = true :=
    squarefreeJumpScan_append_exact (k := 16) (j := 31) (N := 47) (n' := 33) (by decide +kernel) (by decide +kernel) squarefree_2_block_001.1 squarefree_2_block_001.2 h2
  have h0 : squarefreeJumpScan 2 100000 40528 40529 63 1 1 = true :=
    squarefreeJumpScan_append_exact (k := 16) (j := 47) (N := 63) (n' := 17) (by decide +kernel) (by decide +kernel) squarefree_2_block_000.1 squarefree_2_block_000.2 h1
  exact h0

theorem squarefree_2_jump_bounds {n : ℕ} (hn : 1 ≤ n) (hL : n < 64) :
    (((sieveSupport 2 n).card : ℝ)-squarefreeDensity 2*n)^2 ≤
      (1-squarefreeDensity 2)^2*n ∧
    (((sieveSupport 2 n).card : ℝ)-squarefreeDensity 2*(n+1))^2 ≤
      (1-squarefreeDensity 2)^2*(n+1) := by
  have h := squarefreeJumpScan_sound (sieveSupport_card_one 2)
    squarefree_2_linear_certificate (n-1) (by omega)
  have he : 1+(n-1)=n := by omega
  rw [he] at h
  exact squarefreeJumpCell_bounds (by norm_num) hn (by norm_num)
    squarefreeDensity_2_bounds.1 squarefreeDensity_2_bounds.2 h

theorem squarefreeCount_2_error_ge_64 {X : ℝ} (hX : 64 ≤ X) :
    |squarefreeCount 2 X-squarefreeDensity 2*X| ≤
      (1-squarefreeDensity 2)*Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : (2 : ℕ) ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) < 8)
    (fun t ht => by
      have he := realError_abs_le_half_rho (by norm_num : 2 ≤ (2 : ℕ)) ht
      norm_num [discrepancyTable_2.2.2] at he ⊢
      exact he)
    (by norm_num; exact hX)
  norm_num [discrepancyTable_2.1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_2_bounds.2]

theorem squarefreeCount_2_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 2 X-squarefreeDensity 2*X| ≤
      (1-squarefreeDensity 2)*Real.sqrt X := by
  by_cases hL : X < 64
  · exact squarefreeCount_error_of_jump_certificate (L := 64)
      (by linarith [squarefreeDensity_2_bounds.2])
      (fun _ hn hcut => squarefree_2_jump_bounds hn hcut) hX (by simpa using hL)
  · exact squarefreeCount_2_error_ge_64 (le_of_not_gt hL)

theorem squarefreeCount_2_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 2 X-squarefreeDensity 2*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity 2 ≤ κ :=
  squarefreeCount_error_constant_iff_of_optimal (by linarith [squarefreeDensity_2_bounds.2])
    (fun _ hX => squarefreeCount_2_error_optimal hX) κ

theorem squarefree_6_block_000 :
    squarefreeJumpScan 6 100000 30396 30397 8 1 1 = true ∧
    squarefreePrefixAdvance 6 8 1 1 = 3 := by
  exact squarefreeStateScan_certificate (xs := [(2, 1), (3, 1), (4, 1), (5, 2), (6, 2), (7, 3), (8, 3), (9, 3)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_6_linear_certificate :
    squarefreeJumpScan 6 100000 30396 30397 8 1 1 = true := by
  have h0 : squarefreeJumpScan 6 100000 30396 30397 8 1 1 = true :=
    squarefree_6_block_000.1
  exact h0

theorem squarefree_6_jump_bounds {n : ℕ} (hn : 1 ≤ n) (hL : n < 9) :
    (((sieveSupport 6 n).card : ℝ)-squarefreeDensity 6*n)^2 ≤
      (1-squarefreeDensity 6)^2*n ∧
    (((sieveSupport 6 n).card : ℝ)-squarefreeDensity 6*(n+1))^2 ≤
      (1-squarefreeDensity 6)^2*(n+1) := by
  have h := squarefreeJumpScan_sound (sieveSupport_card_one 6)
    squarefree_6_linear_certificate (n-1) (by omega)
  have he : 1+(n-1)=n := by omega
  rw [he] at h
  exact squarefreeJumpCell_bounds (by norm_num) hn (by norm_num)
    squarefreeDensity_6_bounds.1 squarefreeDensity_6_bounds.2 h

theorem squarefreeCount_6_error_ge_9 {X : ℝ} (hX : 9 ≤ X) :
    |squarefreeCount 6 X-squarefreeDensity 6*X| ≤
      (1-squarefreeDensity 6)*Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : (6 : ℕ) ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 2/3) (by norm_num : (0 : ℝ) < 3)
    (fun t ht => by
      have he := realError_abs_le_half_rho (by norm_num : 2 ≤ (6 : ℕ)) ht
      norm_num [discrepancyTable_6.2.2] at he ⊢
      exact he)
    (by norm_num; exact hX)
  norm_num [discrepancyTable_6.1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_6_bounds.2]

theorem squarefreeCount_6_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 6 X-squarefreeDensity 6*X| ≤
      (1-squarefreeDensity 6)*Real.sqrt X := by
  by_cases hL : X < 9
  · exact squarefreeCount_error_of_jump_certificate (L := 9)
      (by linarith [squarefreeDensity_6_bounds.2])
      (fun _ hn hcut => squarefree_6_jump_bounds hn hcut) hX (by simpa using hL)
  · exact squarefreeCount_6_error_ge_9 (le_of_not_gt hL)

theorem squarefreeCount_6_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 6 X-squarefreeDensity 6*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity 6 ≤ κ :=
  squarefreeCount_error_constant_iff_of_optimal (by linarith [squarefreeDensity_6_bounds.2])
    (fun _ hX => squarefreeCount_6_error_optimal hX) κ

theorem squarefree_30_block_000 :
    squarefreeJumpScan 30 100000 25330 25331 15 1 1 = true ∧
    squarefreePrefixAdvance 30 15 1 1 = 4 := by
  exact squarefreeStateScan_certificate (xs := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 2), (9, 2), (10, 2), (11, 3), (12, 3), (13, 4), (14, 4), (15, 4), (16, 4)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem squarefree_30_linear_certificate :
    squarefreeJumpScan 30 100000 25330 25331 15 1 1 = true := by
  have h0 : squarefreeJumpScan 30 100000 25330 25331 15 1 1 = true :=
    squarefree_30_block_000.1
  exact h0

theorem squarefree_30_jump_bounds {n : ℕ} (hn : 1 ≤ n) (hL : n < 16) :
    (((sieveSupport 30 n).card : ℝ)-squarefreeDensity 30*n)^2 ≤
      (1-squarefreeDensity 30)^2*n ∧
    (((sieveSupport 30 n).card : ℝ)-squarefreeDensity 30*(n+1))^2 ≤
      (1-squarefreeDensity 30)^2*(n+1) := by
  have h := squarefreeJumpScan_sound (sieveSupport_card_one 30)
    squarefree_30_linear_certificate (n-1) (by omega)
  have he : 1+(n-1)=n := by omega
  rw [he] at h
  exact squarefreeJumpCell_bounds (by norm_num) hn (by norm_num)
    squarefreeDensity_30_bounds.1 squarefreeDensity_30_bounds.2 h

theorem squarefreeCount_30_error_ge_16 {X : ℝ} (hX : 16 ≤ X) :
    |squarefreeCount 30 X-squarefreeDensity 30*X| ≤
      (1-squarefreeDensity 30)*Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : (30 : ℕ) ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 14/15) (by norm_num : (0 : ℝ) < 4)
    (fun t ht => by
      have he := realError_abs_le_half_rho (by norm_num : 2 ≤ (30 : ℕ)) ht
      norm_num [discrepancyTable_30.2.2] at he ⊢
      exact he)
    (by norm_num; exact hX)
  norm_num [discrepancyTable_30.1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_30_bounds.2]

theorem squarefreeCount_30_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 30 X-squarefreeDensity 30*X| ≤
      (1-squarefreeDensity 30)*Real.sqrt X := by
  by_cases hL : X < 16
  · exact squarefreeCount_error_of_jump_certificate (L := 16)
      (by linarith [squarefreeDensity_30_bounds.2])
      (fun _ hn hcut => squarefree_30_jump_bounds hn hcut) hX (by simpa using hL)
  · exact squarefreeCount_30_error_ge_16 (le_of_not_gt hL)

theorem squarefreeCount_30_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 30 X-squarefreeDensity 30*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity 30 ≤ κ :=
  squarefreeCount_error_constant_iff_of_optimal (by linarith [squarefreeDensity_30_bounds.2])
    (fun _ hX => squarefreeCount_30_error_optimal hX) κ

end BrunTitchmarsh
