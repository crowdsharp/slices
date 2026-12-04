import Subcubic.Wheel210UpsilonUpperCertificates

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_01 :
    wheelUpsilonUpperBlock 100000000 0 16 = 336666669 ∧
    wheelUpsilonUpperBlock 100000000 16 2 = 112500001 ∧
    wheelUpsilonUpperBlock 100000000 18 4 = 111111112 ∧
    wheelUpsilonUpperBlock 100000000 22 6 = 109090910 ∧
    wheelUpsilonUpperBlock 100000000 28 2 = 107142858 ∧
    wheelUpsilonUpperBlock 100000000 30 2 = 106666667 ∧
    wheelUpsilonUpperBlock 100000000 32 4 = 0 ∧
    wheelUpsilonUpperBlock 100000000 36 6 = 210555557 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : wheelUpsilonUpperTerm 100000000 1 = 100000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2 : wheelUpsilonUpperTerm 100000000 2 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h3 : wheelUpsilonUpperTerm 100000000 3 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h4 : wheelUpsilonUpperTerm 100000000 4 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h5 : wheelUpsilonUpperTerm 100000000 5 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h6 : wheelUpsilonUpperTerm 100000000 6 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h7 : wheelUpsilonUpperTerm 100000000 7 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h8 : wheelUpsilonUpperTerm 100000000 8 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h9 : wheelUpsilonUpperTerm 100000000 9 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h10 : wheelUpsilonUpperTerm 100000000 10 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h11 : wheelUpsilonUpperTerm 100000000 11 = 120000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h12 : wheelUpsilonUpperTerm 100000000 12 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h13 : wheelUpsilonUpperTerm 100000000 13 = 116666667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h14 : wheelUpsilonUpperTerm 100000000 14 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h15 : wheelUpsilonUpperTerm 100000000 15 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h16 : wheelUpsilonUpperTerm 100000000 16 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 0 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 0 1 = 100000001 := wheelUpsilonUpperBlock_step b0 h1
    have b2 : wheelUpsilonUpperBlock 100000000 0 2 = 100000001 := wheelUpsilonUpperBlock_step b1 h2
    have b3 : wheelUpsilonUpperBlock 100000000 0 3 = 100000001 := wheelUpsilonUpperBlock_step b2 h3
    have b4 : wheelUpsilonUpperBlock 100000000 0 4 = 100000001 := wheelUpsilonUpperBlock_step b3 h4
    have b5 : wheelUpsilonUpperBlock 100000000 0 5 = 100000001 := wheelUpsilonUpperBlock_step b4 h5
    have b6 : wheelUpsilonUpperBlock 100000000 0 6 = 100000001 := wheelUpsilonUpperBlock_step b5 h6
    have b7 : wheelUpsilonUpperBlock 100000000 0 7 = 100000001 := wheelUpsilonUpperBlock_step b6 h7
    have b8 : wheelUpsilonUpperBlock 100000000 0 8 = 100000001 := wheelUpsilonUpperBlock_step b7 h8
    have b9 : wheelUpsilonUpperBlock 100000000 0 9 = 100000001 := wheelUpsilonUpperBlock_step b8 h9
    have b10 : wheelUpsilonUpperBlock 100000000 0 10 = 100000001 := wheelUpsilonUpperBlock_step b9 h10
    have b11 : wheelUpsilonUpperBlock 100000000 0 11 = 220000002 := wheelUpsilonUpperBlock_step b10 h11
    have b12 : wheelUpsilonUpperBlock 100000000 0 12 = 220000002 := wheelUpsilonUpperBlock_step b11 h12
    have b13 : wheelUpsilonUpperBlock 100000000 0 13 = 336666669 := wheelUpsilonUpperBlock_step b12 h13
    have b14 : wheelUpsilonUpperBlock 100000000 0 14 = 336666669 := wheelUpsilonUpperBlock_step b13 h14
    have b15 : wheelUpsilonUpperBlock 100000000 0 15 = 336666669 := wheelUpsilonUpperBlock_step b14 h15
    have b16 : wheelUpsilonUpperBlock 100000000 0 16 = 336666669 := wheelUpsilonUpperBlock_step b15 h16
    exact b16
  ·
    have h17 : wheelUpsilonUpperTerm 100000000 17 = 112500001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h18 : wheelUpsilonUpperTerm 100000000 18 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 16 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 16 1 = 112500001 := wheelUpsilonUpperBlock_step b0 h17
    have b2 : wheelUpsilonUpperBlock 100000000 16 2 = 112500001 := wheelUpsilonUpperBlock_step b1 h18
    exact b2
  ·
    have h19 : wheelUpsilonUpperTerm 100000000 19 = 111111112 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h20 : wheelUpsilonUpperTerm 100000000 20 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h21 : wheelUpsilonUpperTerm 100000000 21 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h22 : wheelUpsilonUpperTerm 100000000 22 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 18 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 18 1 = 111111112 := wheelUpsilonUpperBlock_step b0 h19
    have b2 : wheelUpsilonUpperBlock 100000000 18 2 = 111111112 := wheelUpsilonUpperBlock_step b1 h20
    have b3 : wheelUpsilonUpperBlock 100000000 18 3 = 111111112 := wheelUpsilonUpperBlock_step b2 h21
    have b4 : wheelUpsilonUpperBlock 100000000 18 4 = 111111112 := wheelUpsilonUpperBlock_step b3 h22
    exact b4
  ·
    have h23 : wheelUpsilonUpperTerm 100000000 23 = 109090910 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h24 : wheelUpsilonUpperTerm 100000000 24 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h25 : wheelUpsilonUpperTerm 100000000 25 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h26 : wheelUpsilonUpperTerm 100000000 26 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h27 : wheelUpsilonUpperTerm 100000000 27 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h28 : wheelUpsilonUpperTerm 100000000 28 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 22 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 22 1 = 109090910 := wheelUpsilonUpperBlock_step b0 h23
    have b2 : wheelUpsilonUpperBlock 100000000 22 2 = 109090910 := wheelUpsilonUpperBlock_step b1 h24
    have b3 : wheelUpsilonUpperBlock 100000000 22 3 = 109090910 := wheelUpsilonUpperBlock_step b2 h25
    have b4 : wheelUpsilonUpperBlock 100000000 22 4 = 109090910 := wheelUpsilonUpperBlock_step b3 h26
    have b5 : wheelUpsilonUpperBlock 100000000 22 5 = 109090910 := wheelUpsilonUpperBlock_step b4 h27
    have b6 : wheelUpsilonUpperBlock 100000000 22 6 = 109090910 := wheelUpsilonUpperBlock_step b5 h28
    exact b6
  ·
    have h29 : wheelUpsilonUpperTerm 100000000 29 = 107142858 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h30 : wheelUpsilonUpperTerm 100000000 30 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 28 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 28 1 = 107142858 := wheelUpsilonUpperBlock_step b0 h29
    have b2 : wheelUpsilonUpperBlock 100000000 28 2 = 107142858 := wheelUpsilonUpperBlock_step b1 h30
    exact b2
  ·
    have h31 : wheelUpsilonUpperTerm 100000000 31 = 106666667 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h32 : wheelUpsilonUpperTerm 100000000 32 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 30 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 30 1 = 106666667 := wheelUpsilonUpperBlock_step b0 h31
    have b2 : wheelUpsilonUpperBlock 100000000 30 2 = 106666667 := wheelUpsilonUpperBlock_step b1 h32
    exact b2
  ·
    have h33 : wheelUpsilonUpperTerm 100000000 33 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h34 : wheelUpsilonUpperTerm 100000000 34 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h35 : wheelUpsilonUpperTerm 100000000 35 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h36 : wheelUpsilonUpperTerm 100000000 36 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 32 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 32 1 = 0 := wheelUpsilonUpperBlock_step b0 h33
    have b2 : wheelUpsilonUpperBlock 100000000 32 2 = 0 := wheelUpsilonUpperBlock_step b1 h34
    have b3 : wheelUpsilonUpperBlock 100000000 32 3 = 0 := wheelUpsilonUpperBlock_step b2 h35
    have b4 : wheelUpsilonUpperBlock 100000000 32 4 = 0 := wheelUpsilonUpperBlock_step b3 h36
    exact b4
  ·
    have h37 : wheelUpsilonUpperTerm 100000000 37 = 105555556 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h38 : wheelUpsilonUpperTerm 100000000 38 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h39 : wheelUpsilonUpperTerm 100000000 39 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h40 : wheelUpsilonUpperTerm 100000000 40 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h41 : wheelUpsilonUpperTerm 100000000 41 = 105000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h42 : wheelUpsilonUpperTerm 100000000 42 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 36 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 36 1 = 105555556 := wheelUpsilonUpperBlock_step b0 h37
    have b2 : wheelUpsilonUpperBlock 100000000 36 2 = 105555556 := wheelUpsilonUpperBlock_step b1 h38
    have b3 : wheelUpsilonUpperBlock 100000000 36 3 = 105555556 := wheelUpsilonUpperBlock_step b2 h39
    have b4 : wheelUpsilonUpperBlock 100000000 36 4 = 105555556 := wheelUpsilonUpperBlock_step b3 h40
    have b5 : wheelUpsilonUpperBlock 100000000 36 5 = 210555557 := wheelUpsilonUpperBlock_step b4 h41
    have b6 : wheelUpsilonUpperBlock 100000000 36 6 = 210555557 := wheelUpsilonUpperBlock_step b5 h42
    exact b6

end Subcubic.Wheel210.UpsilonFinite
