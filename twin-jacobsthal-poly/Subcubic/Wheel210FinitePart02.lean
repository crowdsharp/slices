import Subcubic.Wheel210FinitePart01

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_02 :
    wheelScaledBlock 100000000 28 6 = 6904761 ∧
    wheelScaledBlock 100000000 34 13 = 9832642 ∧
    wheelScaledBlock 100000000 47 17 = 5313879 ∧
    wheelScaledBlock 100000000 64 8 = 2943722 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h29 : wheelScaledTerm 100000000 29 = 3571428 := by
      rw [wheelScaledTerm_of_factors _ _ [29] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h30 : wheelScaledTerm 100000000 30 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h31 : wheelScaledTerm 100000000 31 = 3333333 := by
      rw [wheelScaledTerm_of_factors _ _ [31] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h32 : wheelScaledTerm 100000000 32 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h33 : wheelScaledTerm 100000000 33 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h34 : wheelScaledTerm 100000000 34 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 28 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 28 1 = 3571428 := wheelScaledBlock_step b0 h29
    have b2 : wheelScaledBlock 100000000 28 2 = 3571428 := wheelScaledBlock_step b1 h30
    have b3 : wheelScaledBlock 100000000 28 3 = 6904761 := wheelScaledBlock_step b2 h31
    have b4 : wheelScaledBlock 100000000 28 4 = 6904761 := wheelScaledBlock_step b3 h32
    have b5 : wheelScaledBlock 100000000 28 5 = 6904761 := wheelScaledBlock_step b4 h33
    have b6 : wheelScaledBlock 100000000 28 6 = 6904761 := wheelScaledBlock_step b5 h34
    exact b6
  ·
    have h35 : wheelScaledTerm 100000000 35 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h36 : wheelScaledTerm 100000000 36 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h37 : wheelScaledTerm 100000000 37 = 2777777 := by
      rw [wheelScaledTerm_of_factors _ _ [37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h38 : wheelScaledTerm 100000000 38 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h39 : wheelScaledTerm 100000000 39 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h40 : wheelScaledTerm 100000000 40 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h41 : wheelScaledTerm 100000000 41 = 2500000 := by
      rw [wheelScaledTerm_of_factors _ _ [41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h42 : wheelScaledTerm 100000000 42 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h43 : wheelScaledTerm 100000000 43 = 2380952 := by
      rw [wheelScaledTerm_of_factors _ _ [43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h44 : wheelScaledTerm 100000000 44 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h45 : wheelScaledTerm 100000000 45 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h46 : wheelScaledTerm 100000000 46 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h47 : wheelScaledTerm 100000000 47 = 2173913 := by
      rw [wheelScaledTerm_of_factors _ _ [47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 34 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 34 1 = 0 := wheelScaledBlock_step b0 h35
    have b2 : wheelScaledBlock 100000000 34 2 = 0 := wheelScaledBlock_step b1 h36
    have b3 : wheelScaledBlock 100000000 34 3 = 2777777 := wheelScaledBlock_step b2 h37
    have b4 : wheelScaledBlock 100000000 34 4 = 2777777 := wheelScaledBlock_step b3 h38
    have b5 : wheelScaledBlock 100000000 34 5 = 2777777 := wheelScaledBlock_step b4 h39
    have b6 : wheelScaledBlock 100000000 34 6 = 2777777 := wheelScaledBlock_step b5 h40
    have b7 : wheelScaledBlock 100000000 34 7 = 5277777 := wheelScaledBlock_step b6 h41
    have b8 : wheelScaledBlock 100000000 34 8 = 5277777 := wheelScaledBlock_step b7 h42
    have b9 : wheelScaledBlock 100000000 34 9 = 7658729 := wheelScaledBlock_step b8 h43
    have b10 : wheelScaledBlock 100000000 34 10 = 7658729 := wheelScaledBlock_step b9 h44
    have b11 : wheelScaledBlock 100000000 34 11 = 7658729 := wheelScaledBlock_step b10 h45
    have b12 : wheelScaledBlock 100000000 34 12 = 7658729 := wheelScaledBlock_step b11 h46
    have b13 : wheelScaledBlock 100000000 34 13 = 9832642 := wheelScaledBlock_step b12 h47
    exact b13
  ·
    have h48 : wheelScaledTerm 100000000 48 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h49 : wheelScaledTerm 100000000 49 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h50 : wheelScaledTerm 100000000 50 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h51 : wheelScaledTerm 100000000 51 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h52 : wheelScaledTerm 100000000 52 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h53 : wheelScaledTerm 100000000 53 = 1923076 := by
      rw [wheelScaledTerm_of_factors _ _ [53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h54 : wheelScaledTerm 100000000 54 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h55 : wheelScaledTerm 100000000 55 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h56 : wheelScaledTerm 100000000 56 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h57 : wheelScaledTerm 100000000 57 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h58 : wheelScaledTerm 100000000 58 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h59 : wheelScaledTerm 100000000 59 = 1724137 := by
      rw [wheelScaledTerm_of_factors _ _ [59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h60 : wheelScaledTerm 100000000 60 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h61 : wheelScaledTerm 100000000 61 = 1666666 := by
      rw [wheelScaledTerm_of_factors _ _ [61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h62 : wheelScaledTerm 100000000 62 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h63 : wheelScaledTerm 100000000 63 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h64 : wheelScaledTerm 100000000 64 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 47 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 47 1 = 0 := wheelScaledBlock_step b0 h48
    have b2 : wheelScaledBlock 100000000 47 2 = 0 := wheelScaledBlock_step b1 h49
    have b3 : wheelScaledBlock 100000000 47 3 = 0 := wheelScaledBlock_step b2 h50
    have b4 : wheelScaledBlock 100000000 47 4 = 0 := wheelScaledBlock_step b3 h51
    have b5 : wheelScaledBlock 100000000 47 5 = 0 := wheelScaledBlock_step b4 h52
    have b6 : wheelScaledBlock 100000000 47 6 = 1923076 := wheelScaledBlock_step b5 h53
    have b7 : wheelScaledBlock 100000000 47 7 = 1923076 := wheelScaledBlock_step b6 h54
    have b8 : wheelScaledBlock 100000000 47 8 = 1923076 := wheelScaledBlock_step b7 h55
    have b9 : wheelScaledBlock 100000000 47 9 = 1923076 := wheelScaledBlock_step b8 h56
    have b10 : wheelScaledBlock 100000000 47 10 = 1923076 := wheelScaledBlock_step b9 h57
    have b11 : wheelScaledBlock 100000000 47 11 = 1923076 := wheelScaledBlock_step b10 h58
    have b12 : wheelScaledBlock 100000000 47 12 = 3647213 := wheelScaledBlock_step b11 h59
    have b13 : wheelScaledBlock 100000000 47 13 = 3647213 := wheelScaledBlock_step b12 h60
    have b14 : wheelScaledBlock 100000000 47 14 = 5313879 := wheelScaledBlock_step b13 h61
    have b15 : wheelScaledBlock 100000000 47 15 = 5313879 := wheelScaledBlock_step b14 h62
    have b16 : wheelScaledBlock 100000000 47 16 = 5313879 := wheelScaledBlock_step b15 h63
    have b17 : wheelScaledBlock 100000000 47 17 = 5313879 := wheelScaledBlock_step b16 h64
    exact b17
  ·
    have h65 : wheelScaledTerm 100000000 65 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h66 : wheelScaledTerm 100000000 66 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h67 : wheelScaledTerm 100000000 67 = 1515151 := by
      rw [wheelScaledTerm_of_factors _ _ [67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h68 : wheelScaledTerm 100000000 68 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h69 : wheelScaledTerm 100000000 69 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h70 : wheelScaledTerm 100000000 70 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h71 : wheelScaledTerm 100000000 71 = 1428571 := by
      rw [wheelScaledTerm_of_factors _ _ [71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h72 : wheelScaledTerm 100000000 72 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 64 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 64 1 = 0 := wheelScaledBlock_step b0 h65
    have b2 : wheelScaledBlock 100000000 64 2 = 0 := wheelScaledBlock_step b1 h66
    have b3 : wheelScaledBlock 100000000 64 3 = 1515151 := wheelScaledBlock_step b2 h67
    have b4 : wheelScaledBlock 100000000 64 4 = 1515151 := wheelScaledBlock_step b3 h68
    have b5 : wheelScaledBlock 100000000 64 5 = 1515151 := wheelScaledBlock_step b4 h69
    have b6 : wheelScaledBlock 100000000 64 6 = 1515151 := wheelScaledBlock_step b5 h70
    have b7 : wheelScaledBlock 100000000 64 7 = 2943722 := wheelScaledBlock_step b6 h71
    have b8 : wheelScaledBlock 100000000 64 8 = 2943722 := wheelScaledBlock_step b7 h72
    exact b8

end Subcubic.Wheel210.Finite
