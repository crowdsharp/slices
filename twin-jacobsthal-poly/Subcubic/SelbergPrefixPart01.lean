import Subcubic.SelbergFactorCertificate

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_01 :
    selbergScaledBlock 100000000 0 9 = 191666666 ∧
    selbergScaledBlock 100000000 9 2 = 10000000 ∧
    selbergScaledBlock 100000000 11 2 = 8333333 ∧
    selbergScaledBlock 100000000 13 2 = 12500000 ∧
    selbergScaledBlock 100000000 15 4 = 11805555 ∧
    selbergScaledBlock 100000000 19 4 = 12878787 ∧
    selbergScaledBlock 100000000 23 7 = 3571428 ∧
    selbergScaledBlock 100000000 30 2 = 3333333 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : selbergScaledTerm 100000000 1 = 100000000 := by
      rw [selbergScaledTerm_of_factors _ _ [] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2 : selbergScaledTerm 100000000 2 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3 : selbergScaledTerm 100000000 3 = 50000000 := by
      rw [selbergScaledTerm_of_factors _ _ [3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h4 : selbergScaledTerm 100000000 4 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h5 : selbergScaledTerm 100000000 5 = 25000000 := by
      rw [selbergScaledTerm_of_factors _ _ [5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h6 : selbergScaledTerm 100000000 6 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h7 : selbergScaledTerm 100000000 7 = 16666666 := by
      rw [selbergScaledTerm_of_factors _ _ [7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h8 : selbergScaledTerm 100000000 8 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h9 : selbergScaledTerm 100000000 9 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 0 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 0 1 = 100000000 := selbergScaledBlock_step b0 h1
    have b2 : selbergScaledBlock 100000000 0 2 = 100000000 := selbergScaledBlock_step b1 h2
    have b3 : selbergScaledBlock 100000000 0 3 = 150000000 := selbergScaledBlock_step b2 h3
    have b4 : selbergScaledBlock 100000000 0 4 = 150000000 := selbergScaledBlock_step b3 h4
    have b5 : selbergScaledBlock 100000000 0 5 = 175000000 := selbergScaledBlock_step b4 h5
    have b6 : selbergScaledBlock 100000000 0 6 = 175000000 := selbergScaledBlock_step b5 h6
    have b7 : selbergScaledBlock 100000000 0 7 = 191666666 := selbergScaledBlock_step b6 h7
    have b8 : selbergScaledBlock 100000000 0 8 = 191666666 := selbergScaledBlock_step b7 h8
    have b9 : selbergScaledBlock 100000000 0 9 = 191666666 := selbergScaledBlock_step b8 h9
    exact b9
  ·
    have h10 : selbergScaledTerm 100000000 10 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h11 : selbergScaledTerm 100000000 11 = 10000000 := by
      rw [selbergScaledTerm_of_factors _ _ [11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 9 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 9 1 = 0 := selbergScaledBlock_step b0 h10
    have b2 : selbergScaledBlock 100000000 9 2 = 10000000 := selbergScaledBlock_step b1 h11
    exact b2
  ·
    have h12 : selbergScaledTerm 100000000 12 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h13 : selbergScaledTerm 100000000 13 = 8333333 := by
      rw [selbergScaledTerm_of_factors _ _ [13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 11 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 11 1 = 0 := selbergScaledBlock_step b0 h12
    have b2 : selbergScaledBlock 100000000 11 2 = 8333333 := selbergScaledBlock_step b1 h13
    exact b2
  ·
    have h14 : selbergScaledTerm 100000000 14 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h15 : selbergScaledTerm 100000000 15 = 12500000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 13 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 13 1 = 0 := selbergScaledBlock_step b0 h14
    have b2 : selbergScaledBlock 100000000 13 2 = 12500000 := selbergScaledBlock_step b1 h15
    exact b2
  ·
    have h16 : selbergScaledTerm 100000000 16 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h17 : selbergScaledTerm 100000000 17 = 6250000 := by
      rw [selbergScaledTerm_of_factors _ _ [17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h18 : selbergScaledTerm 100000000 18 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h19 : selbergScaledTerm 100000000 19 = 5555555 := by
      rw [selbergScaledTerm_of_factors _ _ [19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 15 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 15 1 = 0 := selbergScaledBlock_step b0 h16
    have b2 : selbergScaledBlock 100000000 15 2 = 6250000 := selbergScaledBlock_step b1 h17
    have b3 : selbergScaledBlock 100000000 15 3 = 6250000 := selbergScaledBlock_step b2 h18
    have b4 : selbergScaledBlock 100000000 15 4 = 11805555 := selbergScaledBlock_step b3 h19
    exact b4
  ·
    have h20 : selbergScaledTerm 100000000 20 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h21 : selbergScaledTerm 100000000 21 = 8333333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h22 : selbergScaledTerm 100000000 22 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h23 : selbergScaledTerm 100000000 23 = 4545454 := by
      rw [selbergScaledTerm_of_factors _ _ [23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 19 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 19 1 = 0 := selbergScaledBlock_step b0 h20
    have b2 : selbergScaledBlock 100000000 19 2 = 8333333 := selbergScaledBlock_step b1 h21
    have b3 : selbergScaledBlock 100000000 19 3 = 8333333 := selbergScaledBlock_step b2 h22
    have b4 : selbergScaledBlock 100000000 19 4 = 12878787 := selbergScaledBlock_step b3 h23
    exact b4
  ·
    have h24 : selbergScaledTerm 100000000 24 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h25 : selbergScaledTerm 100000000 25 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h26 : selbergScaledTerm 100000000 26 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h27 : selbergScaledTerm 100000000 27 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h28 : selbergScaledTerm 100000000 28 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h29 : selbergScaledTerm 100000000 29 = 3571428 := by
      rw [selbergScaledTerm_of_factors _ _ [29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h30 : selbergScaledTerm 100000000 30 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 23 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 23 1 = 0 := selbergScaledBlock_step b0 h24
    have b2 : selbergScaledBlock 100000000 23 2 = 0 := selbergScaledBlock_step b1 h25
    have b3 : selbergScaledBlock 100000000 23 3 = 0 := selbergScaledBlock_step b2 h26
    have b4 : selbergScaledBlock 100000000 23 4 = 0 := selbergScaledBlock_step b3 h27
    have b5 : selbergScaledBlock 100000000 23 5 = 0 := selbergScaledBlock_step b4 h28
    have b6 : selbergScaledBlock 100000000 23 6 = 3571428 := selbergScaledBlock_step b5 h29
    have b7 : selbergScaledBlock 100000000 23 7 = 3571428 := selbergScaledBlock_step b6 h30
    exact b7
  ·
    have h31 : selbergScaledTerm 100000000 31 = 3333333 := by
      rw [selbergScaledTerm_of_factors _ _ [31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h32 : selbergScaledTerm 100000000 32 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 30 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 30 1 = 3333333 := selbergScaledBlock_step b0 h31
    have b2 : selbergScaledBlock 100000000 30 2 = 3333333 := selbergScaledBlock_step b1 h32
    exact b2

end Subcubic.SelbergFinite
