import Subcubic.UpsilonUpperCertificates

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_01 :
    upsilonUpperBlock 100000000 0 12 = 703333338 ∧
    upsilonUpperBlock 100000000 12 2 = 116666667 ∧
    upsilonUpperBlock 100000000 14 2 = 300000001 ∧
    upsilonUpperBlock 100000000 16 2 = 112500001 ∧
    upsilonUpperBlock 100000000 18 2 = 111111112 ∧
    upsilonUpperBlock 100000000 20 2 = 266666667 ∧
    upsilonUpperBlock 100000000 22 6 = 109090910 ∧
    upsilonUpperBlock 100000000 28 4 = 213809525 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : upsilonUpperTerm 100000000 1 = 100000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2 : upsilonUpperTerm 100000000 2 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3 : upsilonUpperTerm 100000000 3 = 200000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h4 : upsilonUpperTerm 100000000 4 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h5 : upsilonUpperTerm 100000000 5 = 150000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h6 : upsilonUpperTerm 100000000 6 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h7 : upsilonUpperTerm 100000000 7 = 133333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h8 : upsilonUpperTerm 100000000 8 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h9 : upsilonUpperTerm 100000000 9 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h10 : upsilonUpperTerm 100000000 10 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h11 : upsilonUpperTerm 100000000 11 = 120000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h12 : upsilonUpperTerm 100000000 12 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 0 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 0 1 = 100000001 := upsilonUpperBlock_step b0 h1
    have b2 : upsilonUpperBlock 100000000 0 2 = 100000001 := upsilonUpperBlock_step b1 h2
    have b3 : upsilonUpperBlock 100000000 0 3 = 300000002 := upsilonUpperBlock_step b2 h3
    have b4 : upsilonUpperBlock 100000000 0 4 = 300000002 := upsilonUpperBlock_step b3 h4
    have b5 : upsilonUpperBlock 100000000 0 5 = 450000003 := upsilonUpperBlock_step b4 h5
    have b6 : upsilonUpperBlock 100000000 0 6 = 450000003 := upsilonUpperBlock_step b5 h6
    have b7 : upsilonUpperBlock 100000000 0 7 = 583333337 := upsilonUpperBlock_step b6 h7
    have b8 : upsilonUpperBlock 100000000 0 8 = 583333337 := upsilonUpperBlock_step b7 h8
    have b9 : upsilonUpperBlock 100000000 0 9 = 583333337 := upsilonUpperBlock_step b8 h9
    have b10 : upsilonUpperBlock 100000000 0 10 = 583333337 := upsilonUpperBlock_step b9 h10
    have b11 : upsilonUpperBlock 100000000 0 11 = 703333338 := upsilonUpperBlock_step b10 h11
    have b12 : upsilonUpperBlock 100000000 0 12 = 703333338 := upsilonUpperBlock_step b11 h12
    exact b12
  ·
    have h13 : upsilonUpperTerm 100000000 13 = 116666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h14 : upsilonUpperTerm 100000000 14 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 12 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 12 1 = 116666667 := upsilonUpperBlock_step b0 h13
    have b2 : upsilonUpperBlock 100000000 12 2 = 116666667 := upsilonUpperBlock_step b1 h14
    exact b2
  ·
    have h15 : upsilonUpperTerm 100000000 15 = 300000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h16 : upsilonUpperTerm 100000000 16 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 14 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 14 1 = 300000001 := upsilonUpperBlock_step b0 h15
    have b2 : upsilonUpperBlock 100000000 14 2 = 300000001 := upsilonUpperBlock_step b1 h16
    exact b2
  ·
    have h17 : upsilonUpperTerm 100000000 17 = 112500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h18 : upsilonUpperTerm 100000000 18 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 16 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 16 1 = 112500001 := upsilonUpperBlock_step b0 h17
    have b2 : upsilonUpperBlock 100000000 16 2 = 112500001 := upsilonUpperBlock_step b1 h18
    exact b2
  ·
    have h19 : upsilonUpperTerm 100000000 19 = 111111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h20 : upsilonUpperTerm 100000000 20 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 18 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 18 1 = 111111112 := upsilonUpperBlock_step b0 h19
    have b2 : upsilonUpperBlock 100000000 18 2 = 111111112 := upsilonUpperBlock_step b1 h20
    exact b2
  ·
    have h21 : upsilonUpperTerm 100000000 21 = 266666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h22 : upsilonUpperTerm 100000000 22 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 20 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 20 1 = 266666667 := upsilonUpperBlock_step b0 h21
    have b2 : upsilonUpperBlock 100000000 20 2 = 266666667 := upsilonUpperBlock_step b1 h22
    exact b2
  ·
    have h23 : upsilonUpperTerm 100000000 23 = 109090910 := by
      rw [upsilonUpperTerm_of_factors _ _ [23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h24 : upsilonUpperTerm 100000000 24 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h25 : upsilonUpperTerm 100000000 25 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h26 : upsilonUpperTerm 100000000 26 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h27 : upsilonUpperTerm 100000000 27 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h28 : upsilonUpperTerm 100000000 28 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 22 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 22 1 = 109090910 := upsilonUpperBlock_step b0 h23
    have b2 : upsilonUpperBlock 100000000 22 2 = 109090910 := upsilonUpperBlock_step b1 h24
    have b3 : upsilonUpperBlock 100000000 22 3 = 109090910 := upsilonUpperBlock_step b2 h25
    have b4 : upsilonUpperBlock 100000000 22 4 = 109090910 := upsilonUpperBlock_step b3 h26
    have b5 : upsilonUpperBlock 100000000 22 5 = 109090910 := upsilonUpperBlock_step b4 h27
    have b6 : upsilonUpperBlock 100000000 22 6 = 109090910 := upsilonUpperBlock_step b5 h28
    exact b6
  ·
    have h29 : upsilonUpperTerm 100000000 29 = 107142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h30 : upsilonUpperTerm 100000000 30 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h31 : upsilonUpperTerm 100000000 31 = 106666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h32 : upsilonUpperTerm 100000000 32 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 28 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 28 1 = 107142858 := upsilonUpperBlock_step b0 h29
    have b2 : upsilonUpperBlock 100000000 28 2 = 107142858 := upsilonUpperBlock_step b1 h30
    have b3 : upsilonUpperBlock 100000000 28 3 = 213809525 := upsilonUpperBlock_step b2 h31
    have b4 : upsilonUpperBlock 100000000 28 4 = 213809525 := upsilonUpperBlock_step b3 h32
    exact b4

end Subcubic.UpsilonFinite
