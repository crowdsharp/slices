import Subcubic.Wheel210FiniteSupport

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_01 :
    wheelScaledBlock 100000000 0 15 = 118333333 ∧
    wheelScaledBlock 100000000 15 2 = 6250000 ∧
    wheelScaledBlock 100000000 17 5 = 5555555 ∧
    wheelScaledBlock 100000000 22 6 = 4545454 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1 : wheelScaledTerm 100000000 1 = 100000000 := by
      rw [wheelScaledTerm_of_factors _ _ [] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h2 : wheelScaledTerm 100000000 2 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3 : wheelScaledTerm 100000000 3 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h4 : wheelScaledTerm 100000000 4 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h5 : wheelScaledTerm 100000000 5 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h6 : wheelScaledTerm 100000000 6 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h7 : wheelScaledTerm 100000000 7 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h8 : wheelScaledTerm 100000000 8 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h9 : wheelScaledTerm 100000000 9 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h10 : wheelScaledTerm 100000000 10 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h11 : wheelScaledTerm 100000000 11 = 10000000 := by
      rw [wheelScaledTerm_of_factors _ _ [11] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h12 : wheelScaledTerm 100000000 12 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h13 : wheelScaledTerm 100000000 13 = 8333333 := by
      rw [wheelScaledTerm_of_factors _ _ [13] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h14 : wheelScaledTerm 100000000 14 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h15 : wheelScaledTerm 100000000 15 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 0 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 0 1 = 100000000 := wheelScaledBlock_step b0 h1
    have b2 : wheelScaledBlock 100000000 0 2 = 100000000 := wheelScaledBlock_step b1 h2
    have b3 : wheelScaledBlock 100000000 0 3 = 100000000 := wheelScaledBlock_step b2 h3
    have b4 : wheelScaledBlock 100000000 0 4 = 100000000 := wheelScaledBlock_step b3 h4
    have b5 : wheelScaledBlock 100000000 0 5 = 100000000 := wheelScaledBlock_step b4 h5
    have b6 : wheelScaledBlock 100000000 0 6 = 100000000 := wheelScaledBlock_step b5 h6
    have b7 : wheelScaledBlock 100000000 0 7 = 100000000 := wheelScaledBlock_step b6 h7
    have b8 : wheelScaledBlock 100000000 0 8 = 100000000 := wheelScaledBlock_step b7 h8
    have b9 : wheelScaledBlock 100000000 0 9 = 100000000 := wheelScaledBlock_step b8 h9
    have b10 : wheelScaledBlock 100000000 0 10 = 100000000 := wheelScaledBlock_step b9 h10
    have b11 : wheelScaledBlock 100000000 0 11 = 110000000 := wheelScaledBlock_step b10 h11
    have b12 : wheelScaledBlock 100000000 0 12 = 110000000 := wheelScaledBlock_step b11 h12
    have b13 : wheelScaledBlock 100000000 0 13 = 118333333 := wheelScaledBlock_step b12 h13
    have b14 : wheelScaledBlock 100000000 0 14 = 118333333 := wheelScaledBlock_step b13 h14
    have b15 : wheelScaledBlock 100000000 0 15 = 118333333 := wheelScaledBlock_step b14 h15
    exact b15
  ·
    have h16 : wheelScaledTerm 100000000 16 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h17 : wheelScaledTerm 100000000 17 = 6250000 := by
      rw [wheelScaledTerm_of_factors _ _ [17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 15 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 15 1 = 0 := wheelScaledBlock_step b0 h16
    have b2 : wheelScaledBlock 100000000 15 2 = 6250000 := wheelScaledBlock_step b1 h17
    exact b2
  ·
    have h18 : wheelScaledTerm 100000000 18 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h19 : wheelScaledTerm 100000000 19 = 5555555 := by
      rw [wheelScaledTerm_of_factors _ _ [19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h20 : wheelScaledTerm 100000000 20 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h21 : wheelScaledTerm 100000000 21 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h22 : wheelScaledTerm 100000000 22 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 17 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 17 1 = 0 := wheelScaledBlock_step b0 h18
    have b2 : wheelScaledBlock 100000000 17 2 = 5555555 := wheelScaledBlock_step b1 h19
    have b3 : wheelScaledBlock 100000000 17 3 = 5555555 := wheelScaledBlock_step b2 h20
    have b4 : wheelScaledBlock 100000000 17 4 = 5555555 := wheelScaledBlock_step b3 h21
    have b5 : wheelScaledBlock 100000000 17 5 = 5555555 := wheelScaledBlock_step b4 h22
    exact b5
  ·
    have h23 : wheelScaledTerm 100000000 23 = 4545454 := by
      rw [wheelScaledTerm_of_factors _ _ [23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h24 : wheelScaledTerm 100000000 24 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h25 : wheelScaledTerm 100000000 25 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h26 : wheelScaledTerm 100000000 26 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h27 : wheelScaledTerm 100000000 27 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h28 : wheelScaledTerm 100000000 28 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 22 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 22 1 = 4545454 := wheelScaledBlock_step b0 h23
    have b2 : wheelScaledBlock 100000000 22 2 = 4545454 := wheelScaledBlock_step b1 h24
    have b3 : wheelScaledBlock 100000000 22 3 = 4545454 := wheelScaledBlock_step b2 h25
    have b4 : wheelScaledBlock 100000000 22 4 = 4545454 := wheelScaledBlock_step b3 h26
    have b5 : wheelScaledBlock 100000000 22 5 = 4545454 := wheelScaledBlock_step b4 h27
    have b6 : wheelScaledBlock 100000000 22 6 = 4545454 := wheelScaledBlock_step b5 h28
    exact b6

end Subcubic.Wheel210.Finite
