import Subcubic.SelbergFactorCertificate

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_02 :
    selbergScaledBlock 100000000 32 1 = 5000000 ∧
    selbergScaledBlock 100000000 33 6 = 11111109 ∧
    selbergScaledBlock 100000000 39 9 = 7054865 ∧
    selbergScaledBlock 100000000 48 8 = 7548076 ∧
    selbergScaledBlock 100000000 56 8 = 6168580 ∧
    selbergScaledBlock 100000000 64 1 = 2083333 ∧
    selbergScaledBlock 100000000 65 12 = 8272003 ∧
    selbergScaledBlock 100000000 77 14 = 8375028 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h33 : selbergScaledTerm 100000000 33 = 5000000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 32 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 32 1 = 5000000 := selbergScaledBlock_step b0 h33
    exact b1
  ·
    have h34 : selbergScaledTerm 100000000 34 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h35 : selbergScaledTerm 100000000 35 = 4166666 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h36 : selbergScaledTerm 100000000 36 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h37 : selbergScaledTerm 100000000 37 = 2777777 := by
      rw [selbergScaledTerm_of_factors _ _ [37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h38 : selbergScaledTerm 100000000 38 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h39 : selbergScaledTerm 100000000 39 = 4166666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 33 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 33 1 = 0 := selbergScaledBlock_step b0 h34
    have b2 : selbergScaledBlock 100000000 33 2 = 4166666 := selbergScaledBlock_step b1 h35
    have b3 : selbergScaledBlock 100000000 33 3 = 4166666 := selbergScaledBlock_step b2 h36
    have b4 : selbergScaledBlock 100000000 33 4 = 6944443 := selbergScaledBlock_step b3 h37
    have b5 : selbergScaledBlock 100000000 33 5 = 6944443 := selbergScaledBlock_step b4 h38
    have b6 : selbergScaledBlock 100000000 33 6 = 11111109 := selbergScaledBlock_step b5 h39
    exact b6
  ·
    have h40 : selbergScaledTerm 100000000 40 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h41 : selbergScaledTerm 100000000 41 = 2500000 := by
      rw [selbergScaledTerm_of_factors _ _ [41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h42 : selbergScaledTerm 100000000 42 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h43 : selbergScaledTerm 100000000 43 = 2380952 := by
      rw [selbergScaledTerm_of_factors _ _ [43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h44 : selbergScaledTerm 100000000 44 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h45 : selbergScaledTerm 100000000 45 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h46 : selbergScaledTerm 100000000 46 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h47 : selbergScaledTerm 100000000 47 = 2173913 := by
      rw [selbergScaledTerm_of_factors _ _ [47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h48 : selbergScaledTerm 100000000 48 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 39 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 39 1 = 0 := selbergScaledBlock_step b0 h40
    have b2 : selbergScaledBlock 100000000 39 2 = 2500000 := selbergScaledBlock_step b1 h41
    have b3 : selbergScaledBlock 100000000 39 3 = 2500000 := selbergScaledBlock_step b2 h42
    have b4 : selbergScaledBlock 100000000 39 4 = 4880952 := selbergScaledBlock_step b3 h43
    have b5 : selbergScaledBlock 100000000 39 5 = 4880952 := selbergScaledBlock_step b4 h44
    have b6 : selbergScaledBlock 100000000 39 6 = 4880952 := selbergScaledBlock_step b5 h45
    have b7 : selbergScaledBlock 100000000 39 7 = 4880952 := selbergScaledBlock_step b6 h46
    have b8 : selbergScaledBlock 100000000 39 8 = 7054865 := selbergScaledBlock_step b7 h47
    have b9 : selbergScaledBlock 100000000 39 9 = 7054865 := selbergScaledBlock_step b8 h48
    exact b9
  ·
    have h49 : selbergScaledTerm 100000000 49 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h50 : selbergScaledTerm 100000000 50 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h51 : selbergScaledTerm 100000000 51 = 3125000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h52 : selbergScaledTerm 100000000 52 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h53 : selbergScaledTerm 100000000 53 = 1923076 := by
      rw [selbergScaledTerm_of_factors _ _ [53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h54 : selbergScaledTerm 100000000 54 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h55 : selbergScaledTerm 100000000 55 = 2500000 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h56 : selbergScaledTerm 100000000 56 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 48 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 48 1 = 0 := selbergScaledBlock_step b0 h49
    have b2 : selbergScaledBlock 100000000 48 2 = 0 := selbergScaledBlock_step b1 h50
    have b3 : selbergScaledBlock 100000000 48 3 = 3125000 := selbergScaledBlock_step b2 h51
    have b4 : selbergScaledBlock 100000000 48 4 = 3125000 := selbergScaledBlock_step b3 h52
    have b5 : selbergScaledBlock 100000000 48 5 = 5048076 := selbergScaledBlock_step b4 h53
    have b6 : selbergScaledBlock 100000000 48 6 = 5048076 := selbergScaledBlock_step b5 h54
    have b7 : selbergScaledBlock 100000000 48 7 = 7548076 := selbergScaledBlock_step b6 h55
    have b8 : selbergScaledBlock 100000000 48 8 = 7548076 := selbergScaledBlock_step b7 h56
    exact b8
  ·
    have h57 : selbergScaledTerm 100000000 57 = 2777777 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h58 : selbergScaledTerm 100000000 58 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h59 : selbergScaledTerm 100000000 59 = 1724137 := by
      rw [selbergScaledTerm_of_factors _ _ [59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h60 : selbergScaledTerm 100000000 60 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h61 : selbergScaledTerm 100000000 61 = 1666666 := by
      rw [selbergScaledTerm_of_factors _ _ [61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h62 : selbergScaledTerm 100000000 62 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h63 : selbergScaledTerm 100000000 63 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h64 : selbergScaledTerm 100000000 64 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 56 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 56 1 = 2777777 := selbergScaledBlock_step b0 h57
    have b2 : selbergScaledBlock 100000000 56 2 = 2777777 := selbergScaledBlock_step b1 h58
    have b3 : selbergScaledBlock 100000000 56 3 = 4501914 := selbergScaledBlock_step b2 h59
    have b4 : selbergScaledBlock 100000000 56 4 = 4501914 := selbergScaledBlock_step b3 h60
    have b5 : selbergScaledBlock 100000000 56 5 = 6168580 := selbergScaledBlock_step b4 h61
    have b6 : selbergScaledBlock 100000000 56 6 = 6168580 := selbergScaledBlock_step b5 h62
    have b7 : selbergScaledBlock 100000000 56 7 = 6168580 := selbergScaledBlock_step b6 h63
    have b8 : selbergScaledBlock 100000000 56 8 = 6168580 := selbergScaledBlock_step b7 h64
    exact b8
  ·
    have h65 : selbergScaledTerm 100000000 65 = 2083333 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 64 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 64 1 = 2083333 := selbergScaledBlock_step b0 h65
    exact b1
  ·
    have h66 : selbergScaledTerm 100000000 66 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h67 : selbergScaledTerm 100000000 67 = 1515151 := by
      rw [selbergScaledTerm_of_factors _ _ [67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h68 : selbergScaledTerm 100000000 68 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h69 : selbergScaledTerm 100000000 69 = 2272727 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h70 : selbergScaledTerm 100000000 70 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h71 : selbergScaledTerm 100000000 71 = 1428571 := by
      rw [selbergScaledTerm_of_factors _ _ [71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h72 : selbergScaledTerm 100000000 72 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h73 : selbergScaledTerm 100000000 73 = 1388888 := by
      rw [selbergScaledTerm_of_factors _ _ [73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h74 : selbergScaledTerm 100000000 74 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h75 : selbergScaledTerm 100000000 75 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h76 : selbergScaledTerm 100000000 76 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h77 : selbergScaledTerm 100000000 77 = 1666666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 65 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 65 1 = 0 := selbergScaledBlock_step b0 h66
    have b2 : selbergScaledBlock 100000000 65 2 = 1515151 := selbergScaledBlock_step b1 h67
    have b3 : selbergScaledBlock 100000000 65 3 = 1515151 := selbergScaledBlock_step b2 h68
    have b4 : selbergScaledBlock 100000000 65 4 = 3787878 := selbergScaledBlock_step b3 h69
    have b5 : selbergScaledBlock 100000000 65 5 = 3787878 := selbergScaledBlock_step b4 h70
    have b6 : selbergScaledBlock 100000000 65 6 = 5216449 := selbergScaledBlock_step b5 h71
    have b7 : selbergScaledBlock 100000000 65 7 = 5216449 := selbergScaledBlock_step b6 h72
    have b8 : selbergScaledBlock 100000000 65 8 = 6605337 := selbergScaledBlock_step b7 h73
    have b9 : selbergScaledBlock 100000000 65 9 = 6605337 := selbergScaledBlock_step b8 h74
    have b10 : selbergScaledBlock 100000000 65 10 = 6605337 := selbergScaledBlock_step b9 h75
    have b11 : selbergScaledBlock 100000000 65 11 = 6605337 := selbergScaledBlock_step b10 h76
    have b12 : selbergScaledBlock 100000000 65 12 = 8272003 := selbergScaledBlock_step b11 h77
    exact b12
  ·
    have h78 : selbergScaledTerm 100000000 78 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h79 : selbergScaledTerm 100000000 79 = 1282051 := by
      rw [selbergScaledTerm_of_factors _ _ [79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h80 : selbergScaledTerm 100000000 80 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h81 : selbergScaledTerm 100000000 81 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h82 : selbergScaledTerm 100000000 82 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h83 : selbergScaledTerm 100000000 83 = 1219512 := by
      rw [selbergScaledTerm_of_factors _ _ [83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h84 : selbergScaledTerm 100000000 84 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h85 : selbergScaledTerm 100000000 85 = 1562500 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h86 : selbergScaledTerm 100000000 86 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h87 : selbergScaledTerm 100000000 87 = 1785714 := by
      rw [selbergScaledTerm_of_factors _ _ [3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h88 : selbergScaledTerm 100000000 88 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h89 : selbergScaledTerm 100000000 89 = 1136363 := by
      rw [selbergScaledTerm_of_factors _ _ [89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h90 : selbergScaledTerm 100000000 90 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h91 : selbergScaledTerm 100000000 91 = 1388888 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 77 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 77 1 = 0 := selbergScaledBlock_step b0 h78
    have b2 : selbergScaledBlock 100000000 77 2 = 1282051 := selbergScaledBlock_step b1 h79
    have b3 : selbergScaledBlock 100000000 77 3 = 1282051 := selbergScaledBlock_step b2 h80
    have b4 : selbergScaledBlock 100000000 77 4 = 1282051 := selbergScaledBlock_step b3 h81
    have b5 : selbergScaledBlock 100000000 77 5 = 1282051 := selbergScaledBlock_step b4 h82
    have b6 : selbergScaledBlock 100000000 77 6 = 2501563 := selbergScaledBlock_step b5 h83
    have b7 : selbergScaledBlock 100000000 77 7 = 2501563 := selbergScaledBlock_step b6 h84
    have b8 : selbergScaledBlock 100000000 77 8 = 4064063 := selbergScaledBlock_step b7 h85
    have b9 : selbergScaledBlock 100000000 77 9 = 4064063 := selbergScaledBlock_step b8 h86
    have b10 : selbergScaledBlock 100000000 77 10 = 5849777 := selbergScaledBlock_step b9 h87
    have b11 : selbergScaledBlock 100000000 77 11 = 5849777 := selbergScaledBlock_step b10 h88
    have b12 : selbergScaledBlock 100000000 77 12 = 6986140 := selbergScaledBlock_step b11 h89
    have b13 : selbergScaledBlock 100000000 77 13 = 6986140 := selbergScaledBlock_step b12 h90
    have b14 : selbergScaledBlock 100000000 77 14 = 8375028 := selbergScaledBlock_step b13 h91
    exact b14

end Subcubic.SelbergFinite
