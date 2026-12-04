import Subcubic.UpsilonUpperCertificates

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_02 :
    upsilonUpperBlock 100000000 32 2 = 240000001 ∧
    upsilonUpperBlock 100000000 34 6 = 538888891 ∧
    upsilonUpperBlock 100000000 40 10 = 314109733 ∧
    upsilonUpperBlock 100000000 50 14 = 937849989 ∧
    upsilonUpperBlock 100000000 64 20 = 1066850174 ∧
    upsilonUpperBlock 100000000 84 12 = 1020864001 ∧
    upsilonUpperBlock 100000000 96 8 = 306044120 ∧
    upsilonUpperBlock 100000000 104 24 = 1541859141 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h33 : upsilonUpperTerm 100000000 33 = 240000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h34 : upsilonUpperTerm 100000000 34 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 32 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 32 1 = 240000001 := upsilonUpperBlock_step b0 h33
    have b2 : upsilonUpperBlock 100000000 32 2 = 240000001 := upsilonUpperBlock_step b1 h34
    exact b2
  ·
    have h35 : upsilonUpperTerm 100000000 35 = 200000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h36 : upsilonUpperTerm 100000000 36 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h37 : upsilonUpperTerm 100000000 37 = 105555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h38 : upsilonUpperTerm 100000000 38 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h39 : upsilonUpperTerm 100000000 39 = 233333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h40 : upsilonUpperTerm 100000000 40 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 34 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 34 1 = 200000001 := upsilonUpperBlock_step b0 h35
    have b2 : upsilonUpperBlock 100000000 34 2 = 200000001 := upsilonUpperBlock_step b1 h36
    have b3 : upsilonUpperBlock 100000000 34 3 = 305555557 := upsilonUpperBlock_step b2 h37
    have b4 : upsilonUpperBlock 100000000 34 4 = 305555557 := upsilonUpperBlock_step b3 h38
    have b5 : upsilonUpperBlock 100000000 34 5 = 538888891 := upsilonUpperBlock_step b4 h39
    have b6 : upsilonUpperBlock 100000000 34 6 = 538888891 := upsilonUpperBlock_step b5 h40
    exact b6
  ·
    have h41 : upsilonUpperTerm 100000000 41 = 105000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h42 : upsilonUpperTerm 100000000 42 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h43 : upsilonUpperTerm 100000000 43 = 104761905 := by
      rw [upsilonUpperTerm_of_factors _ _ [43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h44 : upsilonUpperTerm 100000000 44 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h45 : upsilonUpperTerm 100000000 45 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h46 : upsilonUpperTerm 100000000 46 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h47 : upsilonUpperTerm 100000000 47 = 104347827 := by
      rw [upsilonUpperTerm_of_factors _ _ [47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h48 : upsilonUpperTerm 100000000 48 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h49 : upsilonUpperTerm 100000000 49 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h50 : upsilonUpperTerm 100000000 50 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 40 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 40 1 = 105000001 := upsilonUpperBlock_step b0 h41
    have b2 : upsilonUpperBlock 100000000 40 2 = 105000001 := upsilonUpperBlock_step b1 h42
    have b3 : upsilonUpperBlock 100000000 40 3 = 209761906 := upsilonUpperBlock_step b2 h43
    have b4 : upsilonUpperBlock 100000000 40 4 = 209761906 := upsilonUpperBlock_step b3 h44
    have b5 : upsilonUpperBlock 100000000 40 5 = 209761906 := upsilonUpperBlock_step b4 h45
    have b6 : upsilonUpperBlock 100000000 40 6 = 209761906 := upsilonUpperBlock_step b5 h46
    have b7 : upsilonUpperBlock 100000000 40 7 = 314109733 := upsilonUpperBlock_step b6 h47
    have b8 : upsilonUpperBlock 100000000 40 8 = 314109733 := upsilonUpperBlock_step b7 h48
    have b9 : upsilonUpperBlock 100000000 40 9 = 314109733 := upsilonUpperBlock_step b8 h49
    have b10 : upsilonUpperBlock 100000000 40 10 = 314109733 := upsilonUpperBlock_step b9 h50
    exact b10
  ·
    have h51 : upsilonUpperTerm 100000000 51 = 225000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h52 : upsilonUpperTerm 100000000 52 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h53 : upsilonUpperTerm 100000000 53 = 103846154 := by
      rw [upsilonUpperTerm_of_factors _ _ [53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h54 : upsilonUpperTerm 100000000 54 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h55 : upsilonUpperTerm 100000000 55 = 180000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h56 : upsilonUpperTerm 100000000 56 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h57 : upsilonUpperTerm 100000000 57 = 222222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h58 : upsilonUpperTerm 100000000 58 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h59 : upsilonUpperTerm 100000000 59 = 103448276 := by
      rw [upsilonUpperTerm_of_factors _ _ [59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h60 : upsilonUpperTerm 100000000 60 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h61 : upsilonUpperTerm 100000000 61 = 103333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h62 : upsilonUpperTerm 100000000 62 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h63 : upsilonUpperTerm 100000000 63 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h64 : upsilonUpperTerm 100000000 64 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 50 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 50 1 = 225000001 := upsilonUpperBlock_step b0 h51
    have b2 : upsilonUpperBlock 100000000 50 2 = 225000001 := upsilonUpperBlock_step b1 h52
    have b3 : upsilonUpperBlock 100000000 50 3 = 328846155 := upsilonUpperBlock_step b2 h53
    have b4 : upsilonUpperBlock 100000000 50 4 = 328846155 := upsilonUpperBlock_step b3 h54
    have b5 : upsilonUpperBlock 100000000 50 5 = 508846156 := upsilonUpperBlock_step b4 h55
    have b6 : upsilonUpperBlock 100000000 50 6 = 508846156 := upsilonUpperBlock_step b5 h56
    have b7 : upsilonUpperBlock 100000000 50 7 = 731068379 := upsilonUpperBlock_step b6 h57
    have b8 : upsilonUpperBlock 100000000 50 8 = 731068379 := upsilonUpperBlock_step b7 h58
    have b9 : upsilonUpperBlock 100000000 50 9 = 834516655 := upsilonUpperBlock_step b8 h59
    have b10 : upsilonUpperBlock 100000000 50 10 = 834516655 := upsilonUpperBlock_step b9 h60
    have b11 : upsilonUpperBlock 100000000 50 11 = 937849989 := upsilonUpperBlock_step b10 h61
    have b12 : upsilonUpperBlock 100000000 50 12 = 937849989 := upsilonUpperBlock_step b11 h62
    have b13 : upsilonUpperBlock 100000000 50 13 = 937849989 := upsilonUpperBlock_step b12 h63
    have b14 : upsilonUpperBlock 100000000 50 14 = 937849989 := upsilonUpperBlock_step b13 h64
    exact b14
  ·
    have h65 : upsilonUpperTerm 100000000 65 = 175000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h66 : upsilonUpperTerm 100000000 66 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h67 : upsilonUpperTerm 100000000 67 = 103030304 := by
      rw [upsilonUpperTerm_of_factors _ _ [67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h68 : upsilonUpperTerm 100000000 68 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h69 : upsilonUpperTerm 100000000 69 = 218181819 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h70 : upsilonUpperTerm 100000000 70 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h71 : upsilonUpperTerm 100000000 71 = 102857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h72 : upsilonUpperTerm 100000000 72 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h73 : upsilonUpperTerm 100000000 73 = 102777778 := by
      rw [upsilonUpperTerm_of_factors _ _ [73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h74 : upsilonUpperTerm 100000000 74 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h75 : upsilonUpperTerm 100000000 75 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h76 : upsilonUpperTerm 100000000 76 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h77 : upsilonUpperTerm 100000000 77 = 160000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h78 : upsilonUpperTerm 100000000 78 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h79 : upsilonUpperTerm 100000000 79 = 102564103 := by
      rw [upsilonUpperTerm_of_factors _ _ [79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h80 : upsilonUpperTerm 100000000 80 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h81 : upsilonUpperTerm 100000000 81 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h82 : upsilonUpperTerm 100000000 82 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h83 : upsilonUpperTerm 100000000 83 = 102439025 := by
      rw [upsilonUpperTerm_of_factors _ _ [83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h84 : upsilonUpperTerm 100000000 84 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 64 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 64 1 = 175000001 := upsilonUpperBlock_step b0 h65
    have b2 : upsilonUpperBlock 100000000 64 2 = 175000001 := upsilonUpperBlock_step b1 h66
    have b3 : upsilonUpperBlock 100000000 64 3 = 278030305 := upsilonUpperBlock_step b2 h67
    have b4 : upsilonUpperBlock 100000000 64 4 = 278030305 := upsilonUpperBlock_step b3 h68
    have b5 : upsilonUpperBlock 100000000 64 5 = 496212124 := upsilonUpperBlock_step b4 h69
    have b6 : upsilonUpperBlock 100000000 64 6 = 496212124 := upsilonUpperBlock_step b5 h70
    have b7 : upsilonUpperBlock 100000000 64 7 = 599069267 := upsilonUpperBlock_step b6 h71
    have b8 : upsilonUpperBlock 100000000 64 8 = 599069267 := upsilonUpperBlock_step b7 h72
    have b9 : upsilonUpperBlock 100000000 64 9 = 701847045 := upsilonUpperBlock_step b8 h73
    have b10 : upsilonUpperBlock 100000000 64 10 = 701847045 := upsilonUpperBlock_step b9 h74
    have b11 : upsilonUpperBlock 100000000 64 11 = 701847045 := upsilonUpperBlock_step b10 h75
    have b12 : upsilonUpperBlock 100000000 64 12 = 701847045 := upsilonUpperBlock_step b11 h76
    have b13 : upsilonUpperBlock 100000000 64 13 = 861847046 := upsilonUpperBlock_step b12 h77
    have b14 : upsilonUpperBlock 100000000 64 14 = 861847046 := upsilonUpperBlock_step b13 h78
    have b15 : upsilonUpperBlock 100000000 64 15 = 964411149 := upsilonUpperBlock_step b14 h79
    have b16 : upsilonUpperBlock 100000000 64 16 = 964411149 := upsilonUpperBlock_step b15 h80
    have b17 : upsilonUpperBlock 100000000 64 17 = 964411149 := upsilonUpperBlock_step b16 h81
    have b18 : upsilonUpperBlock 100000000 64 18 = 964411149 := upsilonUpperBlock_step b17 h82
    have b19 : upsilonUpperBlock 100000000 64 19 = 1066850174 := upsilonUpperBlock_step b18 h83
    have b20 : upsilonUpperBlock 100000000 64 20 = 1066850174 := upsilonUpperBlock_step b19 h84
    exact b20
  ·
    have h85 : upsilonUpperTerm 100000000 85 = 168750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h86 : upsilonUpperTerm 100000000 86 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h87 : upsilonUpperTerm 100000000 87 = 214285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h88 : upsilonUpperTerm 100000000 88 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h89 : upsilonUpperTerm 100000000 89 = 102272728 := by
      rw [upsilonUpperTerm_of_factors _ _ [89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h90 : upsilonUpperTerm 100000000 90 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h91 : upsilonUpperTerm 100000000 91 = 155555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h92 : upsilonUpperTerm 100000000 92 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h93 : upsilonUpperTerm 100000000 93 = 213333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h94 : upsilonUpperTerm 100000000 94 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h95 : upsilonUpperTerm 100000000 95 = 166666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h96 : upsilonUpperTerm 100000000 96 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 84 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 84 1 = 168750001 := upsilonUpperBlock_step b0 h85
    have b2 : upsilonUpperBlock 100000000 84 2 = 168750001 := upsilonUpperBlock_step b1 h86
    have b3 : upsilonUpperBlock 100000000 84 3 = 383035716 := upsilonUpperBlock_step b2 h87
    have b4 : upsilonUpperBlock 100000000 84 4 = 383035716 := upsilonUpperBlock_step b3 h88
    have b5 : upsilonUpperBlock 100000000 84 5 = 485308444 := upsilonUpperBlock_step b4 h89
    have b6 : upsilonUpperBlock 100000000 84 6 = 485308444 := upsilonUpperBlock_step b5 h90
    have b7 : upsilonUpperBlock 100000000 84 7 = 640864000 := upsilonUpperBlock_step b6 h91
    have b8 : upsilonUpperBlock 100000000 84 8 = 640864000 := upsilonUpperBlock_step b7 h92
    have b9 : upsilonUpperBlock 100000000 84 9 = 854197334 := upsilonUpperBlock_step b8 h93
    have b10 : upsilonUpperBlock 100000000 84 10 = 854197334 := upsilonUpperBlock_step b9 h94
    have b11 : upsilonUpperBlock 100000000 84 11 = 1020864001 := upsilonUpperBlock_step b10 h95
    have b12 : upsilonUpperBlock 100000000 84 12 = 1020864001 := upsilonUpperBlock_step b11 h96
    exact b12
  ·
    have h97 : upsilonUpperTerm 100000000 97 = 102083334 := by
      rw [upsilonUpperTerm_of_factors _ _ [97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h98 : upsilonUpperTerm 100000000 98 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h99 : upsilonUpperTerm 100000000 99 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h100 : upsilonUpperTerm 100000000 100 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h101 : upsilonUpperTerm 100000000 101 = 102000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h102 : upsilonUpperTerm 100000000 102 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h103 : upsilonUpperTerm 100000000 103 = 101960785 := by
      rw [upsilonUpperTerm_of_factors _ _ [103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h104 : upsilonUpperTerm 100000000 104 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 96 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 96 1 = 102083334 := upsilonUpperBlock_step b0 h97
    have b2 : upsilonUpperBlock 100000000 96 2 = 102083334 := upsilonUpperBlock_step b1 h98
    have b3 : upsilonUpperBlock 100000000 96 3 = 102083334 := upsilonUpperBlock_step b2 h99
    have b4 : upsilonUpperBlock 100000000 96 4 = 102083334 := upsilonUpperBlock_step b3 h100
    have b5 : upsilonUpperBlock 100000000 96 5 = 204083335 := upsilonUpperBlock_step b4 h101
    have b6 : upsilonUpperBlock 100000000 96 6 = 204083335 := upsilonUpperBlock_step b5 h102
    have b7 : upsilonUpperBlock 100000000 96 7 = 306044120 := upsilonUpperBlock_step b6 h103
    have b8 : upsilonUpperBlock 100000000 96 8 = 306044120 := upsilonUpperBlock_step b7 h104
    exact b8
  ·
    have h105 : upsilonUpperTerm 100000000 105 = 400000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h106 : upsilonUpperTerm 100000000 106 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h107 : upsilonUpperTerm 100000000 107 = 101886793 := by
      rw [upsilonUpperTerm_of_factors _ _ [107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h108 : upsilonUpperTerm 100000000 108 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h109 : upsilonUpperTerm 100000000 109 = 101851852 := by
      rw [upsilonUpperTerm_of_factors _ _ [109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h110 : upsilonUpperTerm 100000000 110 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h111 : upsilonUpperTerm 100000000 111 = 211111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h112 : upsilonUpperTerm 100000000 112 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h113 : upsilonUpperTerm 100000000 113 = 101785715 := by
      rw [upsilonUpperTerm_of_factors _ _ [113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h114 : upsilonUpperTerm 100000000 114 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h115 : upsilonUpperTerm 100000000 115 = 163636364 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h116 : upsilonUpperTerm 100000000 116 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h117 : upsilonUpperTerm 100000000 117 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h118 : upsilonUpperTerm 100000000 118 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h119 : upsilonUpperTerm 100000000 119 = 150000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h120 : upsilonUpperTerm 100000000 120 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h121 : upsilonUpperTerm 100000000 121 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h122 : upsilonUpperTerm 100000000 122 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h123 : upsilonUpperTerm 100000000 123 = 210000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h124 : upsilonUpperTerm 100000000 124 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h125 : upsilonUpperTerm 100000000 125 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h126 : upsilonUpperTerm 100000000 126 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h127 : upsilonUpperTerm 100000000 127 = 101587302 := by
      rw [upsilonUpperTerm_of_factors _ _ [127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h128 : upsilonUpperTerm 100000000 128 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 104 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 104 1 = 400000001 := upsilonUpperBlock_step b0 h105
    have b2 : upsilonUpperBlock 100000000 104 2 = 400000001 := upsilonUpperBlock_step b1 h106
    have b3 : upsilonUpperBlock 100000000 104 3 = 501886794 := upsilonUpperBlock_step b2 h107
    have b4 : upsilonUpperBlock 100000000 104 4 = 501886794 := upsilonUpperBlock_step b3 h108
    have b5 : upsilonUpperBlock 100000000 104 5 = 603738646 := upsilonUpperBlock_step b4 h109
    have b6 : upsilonUpperBlock 100000000 104 6 = 603738646 := upsilonUpperBlock_step b5 h110
    have b7 : upsilonUpperBlock 100000000 104 7 = 814849758 := upsilonUpperBlock_step b6 h111
    have b8 : upsilonUpperBlock 100000000 104 8 = 814849758 := upsilonUpperBlock_step b7 h112
    have b9 : upsilonUpperBlock 100000000 104 9 = 916635473 := upsilonUpperBlock_step b8 h113
    have b10 : upsilonUpperBlock 100000000 104 10 = 916635473 := upsilonUpperBlock_step b9 h114
    have b11 : upsilonUpperBlock 100000000 104 11 = 1080271837 := upsilonUpperBlock_step b10 h115
    have b12 : upsilonUpperBlock 100000000 104 12 = 1080271837 := upsilonUpperBlock_step b11 h116
    have b13 : upsilonUpperBlock 100000000 104 13 = 1080271837 := upsilonUpperBlock_step b12 h117
    have b14 : upsilonUpperBlock 100000000 104 14 = 1080271837 := upsilonUpperBlock_step b13 h118
    have b15 : upsilonUpperBlock 100000000 104 15 = 1230271838 := upsilonUpperBlock_step b14 h119
    have b16 : upsilonUpperBlock 100000000 104 16 = 1230271838 := upsilonUpperBlock_step b15 h120
    have b17 : upsilonUpperBlock 100000000 104 17 = 1230271838 := upsilonUpperBlock_step b16 h121
    have b18 : upsilonUpperBlock 100000000 104 18 = 1230271838 := upsilonUpperBlock_step b17 h122
    have b19 : upsilonUpperBlock 100000000 104 19 = 1440271839 := upsilonUpperBlock_step b18 h123
    have b20 : upsilonUpperBlock 100000000 104 20 = 1440271839 := upsilonUpperBlock_step b19 h124
    have b21 : upsilonUpperBlock 100000000 104 21 = 1440271839 := upsilonUpperBlock_step b20 h125
    have b22 : upsilonUpperBlock 100000000 104 22 = 1440271839 := upsilonUpperBlock_step b21 h126
    have b23 : upsilonUpperBlock 100000000 104 23 = 1541859141 := upsilonUpperBlock_step b22 h127
    have b24 : upsilonUpperBlock 100000000 104 24 = 1541859141 := upsilonUpperBlock_step b23 h128
    exact b24

end Subcubic.UpsilonFinite
