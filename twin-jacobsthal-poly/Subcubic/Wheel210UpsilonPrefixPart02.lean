import Subcubic.Wheel210UpsilonUpperCertificates

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_02 :
    wheelUpsilonUpperBlock 100000000 42 4 = 104761905 ∧
    wheelUpsilonUpperBlock 100000000 46 12 = 208193981 ∧
    wheelUpsilonUpperBlock 100000000 58 6 = 206781610 ∧
    wheelUpsilonUpperBlock 100000000 64 6 = 103030304 ∧
    wheelUpsilonUpperBlock 100000000 70 18 = 410638049 ∧
    wheelUpsilonUpperBlock 100000000 88 8 = 102272728 ∧
    wheelUpsilonUpperBlock 100000000 96 12 = 407930913 ∧
    wheelUpsilonUpperBlock 100000000 108 20 = 305224869 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h43 : wheelUpsilonUpperTerm 100000000 43 = 104761905 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h44 : wheelUpsilonUpperTerm 100000000 44 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h45 : wheelUpsilonUpperTerm 100000000 45 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h46 : wheelUpsilonUpperTerm 100000000 46 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 42 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 42 1 = 104761905 := wheelUpsilonUpperBlock_step b0 h43
    have b2 : wheelUpsilonUpperBlock 100000000 42 2 = 104761905 := wheelUpsilonUpperBlock_step b1 h44
    have b3 : wheelUpsilonUpperBlock 100000000 42 3 = 104761905 := wheelUpsilonUpperBlock_step b2 h45
    have b4 : wheelUpsilonUpperBlock 100000000 42 4 = 104761905 := wheelUpsilonUpperBlock_step b3 h46
    exact b4
  ·
    have h47 : wheelUpsilonUpperTerm 100000000 47 = 104347827 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h48 : wheelUpsilonUpperTerm 100000000 48 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h49 : wheelUpsilonUpperTerm 100000000 49 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h50 : wheelUpsilonUpperTerm 100000000 50 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h51 : wheelUpsilonUpperTerm 100000000 51 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h52 : wheelUpsilonUpperTerm 100000000 52 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h53 : wheelUpsilonUpperTerm 100000000 53 = 103846154 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h54 : wheelUpsilonUpperTerm 100000000 54 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h55 : wheelUpsilonUpperTerm 100000000 55 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h56 : wheelUpsilonUpperTerm 100000000 56 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h57 : wheelUpsilonUpperTerm 100000000 57 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h58 : wheelUpsilonUpperTerm 100000000 58 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 46 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 46 1 = 104347827 := wheelUpsilonUpperBlock_step b0 h47
    have b2 : wheelUpsilonUpperBlock 100000000 46 2 = 104347827 := wheelUpsilonUpperBlock_step b1 h48
    have b3 : wheelUpsilonUpperBlock 100000000 46 3 = 104347827 := wheelUpsilonUpperBlock_step b2 h49
    have b4 : wheelUpsilonUpperBlock 100000000 46 4 = 104347827 := wheelUpsilonUpperBlock_step b3 h50
    have b5 : wheelUpsilonUpperBlock 100000000 46 5 = 104347827 := wheelUpsilonUpperBlock_step b4 h51
    have b6 : wheelUpsilonUpperBlock 100000000 46 6 = 104347827 := wheelUpsilonUpperBlock_step b5 h52
    have b7 : wheelUpsilonUpperBlock 100000000 46 7 = 208193981 := wheelUpsilonUpperBlock_step b6 h53
    have b8 : wheelUpsilonUpperBlock 100000000 46 8 = 208193981 := wheelUpsilonUpperBlock_step b7 h54
    have b9 : wheelUpsilonUpperBlock 100000000 46 9 = 208193981 := wheelUpsilonUpperBlock_step b8 h55
    have b10 : wheelUpsilonUpperBlock 100000000 46 10 = 208193981 := wheelUpsilonUpperBlock_step b9 h56
    have b11 : wheelUpsilonUpperBlock 100000000 46 11 = 208193981 := wheelUpsilonUpperBlock_step b10 h57
    have b12 : wheelUpsilonUpperBlock 100000000 46 12 = 208193981 := wheelUpsilonUpperBlock_step b11 h58
    exact b12
  ·
    have h59 : wheelUpsilonUpperTerm 100000000 59 = 103448276 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h60 : wheelUpsilonUpperTerm 100000000 60 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h61 : wheelUpsilonUpperTerm 100000000 61 = 103333334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h62 : wheelUpsilonUpperTerm 100000000 62 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h63 : wheelUpsilonUpperTerm 100000000 63 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h64 : wheelUpsilonUpperTerm 100000000 64 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 58 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 58 1 = 103448276 := wheelUpsilonUpperBlock_step b0 h59
    have b2 : wheelUpsilonUpperBlock 100000000 58 2 = 103448276 := wheelUpsilonUpperBlock_step b1 h60
    have b3 : wheelUpsilonUpperBlock 100000000 58 3 = 206781610 := wheelUpsilonUpperBlock_step b2 h61
    have b4 : wheelUpsilonUpperBlock 100000000 58 4 = 206781610 := wheelUpsilonUpperBlock_step b3 h62
    have b5 : wheelUpsilonUpperBlock 100000000 58 5 = 206781610 := wheelUpsilonUpperBlock_step b4 h63
    have b6 : wheelUpsilonUpperBlock 100000000 58 6 = 206781610 := wheelUpsilonUpperBlock_step b5 h64
    exact b6
  ·
    have h65 : wheelUpsilonUpperTerm 100000000 65 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h66 : wheelUpsilonUpperTerm 100000000 66 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h67 : wheelUpsilonUpperTerm 100000000 67 = 103030304 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h68 : wheelUpsilonUpperTerm 100000000 68 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h69 : wheelUpsilonUpperTerm 100000000 69 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h70 : wheelUpsilonUpperTerm 100000000 70 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 64 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 64 1 = 0 := wheelUpsilonUpperBlock_step b0 h65
    have b2 : wheelUpsilonUpperBlock 100000000 64 2 = 0 := wheelUpsilonUpperBlock_step b1 h66
    have b3 : wheelUpsilonUpperBlock 100000000 64 3 = 103030304 := wheelUpsilonUpperBlock_step b2 h67
    have b4 : wheelUpsilonUpperBlock 100000000 64 4 = 103030304 := wheelUpsilonUpperBlock_step b3 h68
    have b5 : wheelUpsilonUpperBlock 100000000 64 5 = 103030304 := wheelUpsilonUpperBlock_step b4 h69
    have b6 : wheelUpsilonUpperBlock 100000000 64 6 = 103030304 := wheelUpsilonUpperBlock_step b5 h70
    exact b6
  ·
    have h71 : wheelUpsilonUpperTerm 100000000 71 = 102857143 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h72 : wheelUpsilonUpperTerm 100000000 72 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h73 : wheelUpsilonUpperTerm 100000000 73 = 102777778 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h74 : wheelUpsilonUpperTerm 100000000 74 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h75 : wheelUpsilonUpperTerm 100000000 75 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h76 : wheelUpsilonUpperTerm 100000000 76 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h77 : wheelUpsilonUpperTerm 100000000 77 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h78 : wheelUpsilonUpperTerm 100000000 78 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h79 : wheelUpsilonUpperTerm 100000000 79 = 102564103 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h80 : wheelUpsilonUpperTerm 100000000 80 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h81 : wheelUpsilonUpperTerm 100000000 81 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h82 : wheelUpsilonUpperTerm 100000000 82 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h83 : wheelUpsilonUpperTerm 100000000 83 = 102439025 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h84 : wheelUpsilonUpperTerm 100000000 84 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h85 : wheelUpsilonUpperTerm 100000000 85 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h86 : wheelUpsilonUpperTerm 100000000 86 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h87 : wheelUpsilonUpperTerm 100000000 87 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h88 : wheelUpsilonUpperTerm 100000000 88 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 70 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 70 1 = 102857143 := wheelUpsilonUpperBlock_step b0 h71
    have b2 : wheelUpsilonUpperBlock 100000000 70 2 = 102857143 := wheelUpsilonUpperBlock_step b1 h72
    have b3 : wheelUpsilonUpperBlock 100000000 70 3 = 205634921 := wheelUpsilonUpperBlock_step b2 h73
    have b4 : wheelUpsilonUpperBlock 100000000 70 4 = 205634921 := wheelUpsilonUpperBlock_step b3 h74
    have b5 : wheelUpsilonUpperBlock 100000000 70 5 = 205634921 := wheelUpsilonUpperBlock_step b4 h75
    have b6 : wheelUpsilonUpperBlock 100000000 70 6 = 205634921 := wheelUpsilonUpperBlock_step b5 h76
    have b7 : wheelUpsilonUpperBlock 100000000 70 7 = 205634921 := wheelUpsilonUpperBlock_step b6 h77
    have b8 : wheelUpsilonUpperBlock 100000000 70 8 = 205634921 := wheelUpsilonUpperBlock_step b7 h78
    have b9 : wheelUpsilonUpperBlock 100000000 70 9 = 308199024 := wheelUpsilonUpperBlock_step b8 h79
    have b10 : wheelUpsilonUpperBlock 100000000 70 10 = 308199024 := wheelUpsilonUpperBlock_step b9 h80
    have b11 : wheelUpsilonUpperBlock 100000000 70 11 = 308199024 := wheelUpsilonUpperBlock_step b10 h81
    have b12 : wheelUpsilonUpperBlock 100000000 70 12 = 308199024 := wheelUpsilonUpperBlock_step b11 h82
    have b13 : wheelUpsilonUpperBlock 100000000 70 13 = 410638049 := wheelUpsilonUpperBlock_step b12 h83
    have b14 : wheelUpsilonUpperBlock 100000000 70 14 = 410638049 := wheelUpsilonUpperBlock_step b13 h84
    have b15 : wheelUpsilonUpperBlock 100000000 70 15 = 410638049 := wheelUpsilonUpperBlock_step b14 h85
    have b16 : wheelUpsilonUpperBlock 100000000 70 16 = 410638049 := wheelUpsilonUpperBlock_step b15 h86
    have b17 : wheelUpsilonUpperBlock 100000000 70 17 = 410638049 := wheelUpsilonUpperBlock_step b16 h87
    have b18 : wheelUpsilonUpperBlock 100000000 70 18 = 410638049 := wheelUpsilonUpperBlock_step b17 h88
    exact b18
  ·
    have h89 : wheelUpsilonUpperTerm 100000000 89 = 102272728 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h90 : wheelUpsilonUpperTerm 100000000 90 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h91 : wheelUpsilonUpperTerm 100000000 91 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h92 : wheelUpsilonUpperTerm 100000000 92 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h93 : wheelUpsilonUpperTerm 100000000 93 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h94 : wheelUpsilonUpperTerm 100000000 94 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h95 : wheelUpsilonUpperTerm 100000000 95 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h96 : wheelUpsilonUpperTerm 100000000 96 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 88 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 88 1 = 102272728 := wheelUpsilonUpperBlock_step b0 h89
    have b2 : wheelUpsilonUpperBlock 100000000 88 2 = 102272728 := wheelUpsilonUpperBlock_step b1 h90
    have b3 : wheelUpsilonUpperBlock 100000000 88 3 = 102272728 := wheelUpsilonUpperBlock_step b2 h91
    have b4 : wheelUpsilonUpperBlock 100000000 88 4 = 102272728 := wheelUpsilonUpperBlock_step b3 h92
    have b5 : wheelUpsilonUpperBlock 100000000 88 5 = 102272728 := wheelUpsilonUpperBlock_step b4 h93
    have b6 : wheelUpsilonUpperBlock 100000000 88 6 = 102272728 := wheelUpsilonUpperBlock_step b5 h94
    have b7 : wheelUpsilonUpperBlock 100000000 88 7 = 102272728 := wheelUpsilonUpperBlock_step b6 h95
    have b8 : wheelUpsilonUpperBlock 100000000 88 8 = 102272728 := wheelUpsilonUpperBlock_step b7 h96
    exact b8
  ·
    have h97 : wheelUpsilonUpperTerm 100000000 97 = 102083334 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h98 : wheelUpsilonUpperTerm 100000000 98 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h99 : wheelUpsilonUpperTerm 100000000 99 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h100 : wheelUpsilonUpperTerm 100000000 100 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h101 : wheelUpsilonUpperTerm 100000000 101 = 102000001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h102 : wheelUpsilonUpperTerm 100000000 102 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h103 : wheelUpsilonUpperTerm 100000000 103 = 101960785 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h104 : wheelUpsilonUpperTerm 100000000 104 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h105 : wheelUpsilonUpperTerm 100000000 105 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h106 : wheelUpsilonUpperTerm 100000000 106 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h107 : wheelUpsilonUpperTerm 100000000 107 = 101886793 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h108 : wheelUpsilonUpperTerm 100000000 108 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 96 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 96 1 = 102083334 := wheelUpsilonUpperBlock_step b0 h97
    have b2 : wheelUpsilonUpperBlock 100000000 96 2 = 102083334 := wheelUpsilonUpperBlock_step b1 h98
    have b3 : wheelUpsilonUpperBlock 100000000 96 3 = 102083334 := wheelUpsilonUpperBlock_step b2 h99
    have b4 : wheelUpsilonUpperBlock 100000000 96 4 = 102083334 := wheelUpsilonUpperBlock_step b3 h100
    have b5 : wheelUpsilonUpperBlock 100000000 96 5 = 204083335 := wheelUpsilonUpperBlock_step b4 h101
    have b6 : wheelUpsilonUpperBlock 100000000 96 6 = 204083335 := wheelUpsilonUpperBlock_step b5 h102
    have b7 : wheelUpsilonUpperBlock 100000000 96 7 = 306044120 := wheelUpsilonUpperBlock_step b6 h103
    have b8 : wheelUpsilonUpperBlock 100000000 96 8 = 306044120 := wheelUpsilonUpperBlock_step b7 h104
    have b9 : wheelUpsilonUpperBlock 100000000 96 9 = 306044120 := wheelUpsilonUpperBlock_step b8 h105
    have b10 : wheelUpsilonUpperBlock 100000000 96 10 = 306044120 := wheelUpsilonUpperBlock_step b9 h106
    have b11 : wheelUpsilonUpperBlock 100000000 96 11 = 407930913 := wheelUpsilonUpperBlock_step b10 h107
    have b12 : wheelUpsilonUpperBlock 100000000 96 12 = 407930913 := wheelUpsilonUpperBlock_step b11 h108
    exact b12
  ·
    have h109 : wheelUpsilonUpperTerm 100000000 109 = 101851852 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h110 : wheelUpsilonUpperTerm 100000000 110 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h111 : wheelUpsilonUpperTerm 100000000 111 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h112 : wheelUpsilonUpperTerm 100000000 112 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h113 : wheelUpsilonUpperTerm 100000000 113 = 101785715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h114 : wheelUpsilonUpperTerm 100000000 114 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h115 : wheelUpsilonUpperTerm 100000000 115 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h116 : wheelUpsilonUpperTerm 100000000 116 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h117 : wheelUpsilonUpperTerm 100000000 117 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h118 : wheelUpsilonUpperTerm 100000000 118 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h119 : wheelUpsilonUpperTerm 100000000 119 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h120 : wheelUpsilonUpperTerm 100000000 120 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h121 : wheelUpsilonUpperTerm 100000000 121 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h122 : wheelUpsilonUpperTerm 100000000 122 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h123 : wheelUpsilonUpperTerm 100000000 123 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h124 : wheelUpsilonUpperTerm 100000000 124 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h125 : wheelUpsilonUpperTerm 100000000 125 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h126 : wheelUpsilonUpperTerm 100000000 126 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h127 : wheelUpsilonUpperTerm 100000000 127 = 101587302 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h128 : wheelUpsilonUpperTerm 100000000 128 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 108 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 108 1 = 101851852 := wheelUpsilonUpperBlock_step b0 h109
    have b2 : wheelUpsilonUpperBlock 100000000 108 2 = 101851852 := wheelUpsilonUpperBlock_step b1 h110
    have b3 : wheelUpsilonUpperBlock 100000000 108 3 = 101851852 := wheelUpsilonUpperBlock_step b2 h111
    have b4 : wheelUpsilonUpperBlock 100000000 108 4 = 101851852 := wheelUpsilonUpperBlock_step b3 h112
    have b5 : wheelUpsilonUpperBlock 100000000 108 5 = 203637567 := wheelUpsilonUpperBlock_step b4 h113
    have b6 : wheelUpsilonUpperBlock 100000000 108 6 = 203637567 := wheelUpsilonUpperBlock_step b5 h114
    have b7 : wheelUpsilonUpperBlock 100000000 108 7 = 203637567 := wheelUpsilonUpperBlock_step b6 h115
    have b8 : wheelUpsilonUpperBlock 100000000 108 8 = 203637567 := wheelUpsilonUpperBlock_step b7 h116
    have b9 : wheelUpsilonUpperBlock 100000000 108 9 = 203637567 := wheelUpsilonUpperBlock_step b8 h117
    have b10 : wheelUpsilonUpperBlock 100000000 108 10 = 203637567 := wheelUpsilonUpperBlock_step b9 h118
    have b11 : wheelUpsilonUpperBlock 100000000 108 11 = 203637567 := wheelUpsilonUpperBlock_step b10 h119
    have b12 : wheelUpsilonUpperBlock 100000000 108 12 = 203637567 := wheelUpsilonUpperBlock_step b11 h120
    have b13 : wheelUpsilonUpperBlock 100000000 108 13 = 203637567 := wheelUpsilonUpperBlock_step b12 h121
    have b14 : wheelUpsilonUpperBlock 100000000 108 14 = 203637567 := wheelUpsilonUpperBlock_step b13 h122
    have b15 : wheelUpsilonUpperBlock 100000000 108 15 = 203637567 := wheelUpsilonUpperBlock_step b14 h123
    have b16 : wheelUpsilonUpperBlock 100000000 108 16 = 203637567 := wheelUpsilonUpperBlock_step b15 h124
    have b17 : wheelUpsilonUpperBlock 100000000 108 17 = 203637567 := wheelUpsilonUpperBlock_step b16 h125
    have b18 : wheelUpsilonUpperBlock 100000000 108 18 = 203637567 := wheelUpsilonUpperBlock_step b17 h126
    have b19 : wheelUpsilonUpperBlock 100000000 108 19 = 305224869 := wheelUpsilonUpperBlock_step b18 h127
    have b20 : wheelUpsilonUpperBlock 100000000 108 20 = 305224869 := wheelUpsilonUpperBlock_step b19 h128
    exact b20

end Subcubic.Wheel210.UpsilonFinite
