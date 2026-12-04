import Subcubic.Wheel210FinitePart02

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_03 :
    wheelScaledBlock 100000000 72 31 = 8048872 ∧
    wheelScaledBlock 100000000 103 18 = 2762178 ∧
    wheelScaledBlock 100000000 121 7 = 793650 ∧
    wheelScaledBlock 100000000 128 15 = 3062494 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h73 : wheelScaledTerm 100000000 73 = 1388888 := by
      rw [wheelScaledTerm_of_factors _ _ [73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h74 : wheelScaledTerm 100000000 74 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h75 : wheelScaledTerm 100000000 75 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h76 : wheelScaledTerm 100000000 76 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h77 : wheelScaledTerm 100000000 77 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h78 : wheelScaledTerm 100000000 78 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h79 : wheelScaledTerm 100000000 79 = 1282051 := by
      rw [wheelScaledTerm_of_factors _ _ [79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h80 : wheelScaledTerm 100000000 80 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h81 : wheelScaledTerm 100000000 81 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h82 : wheelScaledTerm 100000000 82 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h83 : wheelScaledTerm 100000000 83 = 1219512 := by
      rw [wheelScaledTerm_of_factors _ _ [83] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h84 : wheelScaledTerm 100000000 84 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h85 : wheelScaledTerm 100000000 85 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h86 : wheelScaledTerm 100000000 86 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h87 : wheelScaledTerm 100000000 87 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h88 : wheelScaledTerm 100000000 88 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h89 : wheelScaledTerm 100000000 89 = 1136363 := by
      rw [wheelScaledTerm_of_factors _ _ [89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h90 : wheelScaledTerm 100000000 90 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h91 : wheelScaledTerm 100000000 91 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h92 : wheelScaledTerm 100000000 92 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h93 : wheelScaledTerm 100000000 93 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h94 : wheelScaledTerm 100000000 94 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h95 : wheelScaledTerm 100000000 95 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h96 : wheelScaledTerm 100000000 96 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h97 : wheelScaledTerm 100000000 97 = 1041666 := by
      rw [wheelScaledTerm_of_factors _ _ [97] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h98 : wheelScaledTerm 100000000 98 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h99 : wheelScaledTerm 100000000 99 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h100 : wheelScaledTerm 100000000 100 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h101 : wheelScaledTerm 100000000 101 = 1000000 := by
      rw [wheelScaledTerm_of_factors _ _ [101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h102 : wheelScaledTerm 100000000 102 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h103 : wheelScaledTerm 100000000 103 = 980392 := by
      rw [wheelScaledTerm_of_factors _ _ [103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 72 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 72 1 = 1388888 := wheelScaledBlock_step b0 h73
    have b2 : wheelScaledBlock 100000000 72 2 = 1388888 := wheelScaledBlock_step b1 h74
    have b3 : wheelScaledBlock 100000000 72 3 = 1388888 := wheelScaledBlock_step b2 h75
    have b4 : wheelScaledBlock 100000000 72 4 = 1388888 := wheelScaledBlock_step b3 h76
    have b5 : wheelScaledBlock 100000000 72 5 = 1388888 := wheelScaledBlock_step b4 h77
    have b6 : wheelScaledBlock 100000000 72 6 = 1388888 := wheelScaledBlock_step b5 h78
    have b7 : wheelScaledBlock 100000000 72 7 = 2670939 := wheelScaledBlock_step b6 h79
    have b8 : wheelScaledBlock 100000000 72 8 = 2670939 := wheelScaledBlock_step b7 h80
    have b9 : wheelScaledBlock 100000000 72 9 = 2670939 := wheelScaledBlock_step b8 h81
    have b10 : wheelScaledBlock 100000000 72 10 = 2670939 := wheelScaledBlock_step b9 h82
    have b11 : wheelScaledBlock 100000000 72 11 = 3890451 := wheelScaledBlock_step b10 h83
    have b12 : wheelScaledBlock 100000000 72 12 = 3890451 := wheelScaledBlock_step b11 h84
    have b13 : wheelScaledBlock 100000000 72 13 = 3890451 := wheelScaledBlock_step b12 h85
    have b14 : wheelScaledBlock 100000000 72 14 = 3890451 := wheelScaledBlock_step b13 h86
    have b15 : wheelScaledBlock 100000000 72 15 = 3890451 := wheelScaledBlock_step b14 h87
    have b16 : wheelScaledBlock 100000000 72 16 = 3890451 := wheelScaledBlock_step b15 h88
    have b17 : wheelScaledBlock 100000000 72 17 = 5026814 := wheelScaledBlock_step b16 h89
    have b18 : wheelScaledBlock 100000000 72 18 = 5026814 := wheelScaledBlock_step b17 h90
    have b19 : wheelScaledBlock 100000000 72 19 = 5026814 := wheelScaledBlock_step b18 h91
    have b20 : wheelScaledBlock 100000000 72 20 = 5026814 := wheelScaledBlock_step b19 h92
    have b21 : wheelScaledBlock 100000000 72 21 = 5026814 := wheelScaledBlock_step b20 h93
    have b22 : wheelScaledBlock 100000000 72 22 = 5026814 := wheelScaledBlock_step b21 h94
    have b23 : wheelScaledBlock 100000000 72 23 = 5026814 := wheelScaledBlock_step b22 h95
    have b24 : wheelScaledBlock 100000000 72 24 = 5026814 := wheelScaledBlock_step b23 h96
    have b25 : wheelScaledBlock 100000000 72 25 = 6068480 := wheelScaledBlock_step b24 h97
    have b26 : wheelScaledBlock 100000000 72 26 = 6068480 := wheelScaledBlock_step b25 h98
    have b27 : wheelScaledBlock 100000000 72 27 = 6068480 := wheelScaledBlock_step b26 h99
    have b28 : wheelScaledBlock 100000000 72 28 = 6068480 := wheelScaledBlock_step b27 h100
    have b29 : wheelScaledBlock 100000000 72 29 = 7068480 := wheelScaledBlock_step b28 h101
    have b30 : wheelScaledBlock 100000000 72 30 = 7068480 := wheelScaledBlock_step b29 h102
    have b31 : wheelScaledBlock 100000000 72 31 = 8048872 := wheelScaledBlock_step b30 h103
    exact b31
  ·
    have h104 : wheelScaledTerm 100000000 104 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h105 : wheelScaledTerm 100000000 105 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h106 : wheelScaledTerm 100000000 106 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h107 : wheelScaledTerm 100000000 107 = 943396 := by
      rw [wheelScaledTerm_of_factors _ _ [107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h108 : wheelScaledTerm 100000000 108 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h109 : wheelScaledTerm 100000000 109 = 925925 := by
      rw [wheelScaledTerm_of_factors _ _ [109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h110 : wheelScaledTerm 100000000 110 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h111 : wheelScaledTerm 100000000 111 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h112 : wheelScaledTerm 100000000 112 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h113 : wheelScaledTerm 100000000 113 = 892857 := by
      rw [wheelScaledTerm_of_factors _ _ [113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h114 : wheelScaledTerm 100000000 114 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h115 : wheelScaledTerm 100000000 115 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h116 : wheelScaledTerm 100000000 116 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h117 : wheelScaledTerm 100000000 117 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h118 : wheelScaledTerm 100000000 118 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h119 : wheelScaledTerm 100000000 119 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h120 : wheelScaledTerm 100000000 120 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h121 : wheelScaledTerm 100000000 121 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,11] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 103 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 103 1 = 0 := wheelScaledBlock_step b0 h104
    have b2 : wheelScaledBlock 100000000 103 2 = 0 := wheelScaledBlock_step b1 h105
    have b3 : wheelScaledBlock 100000000 103 3 = 0 := wheelScaledBlock_step b2 h106
    have b4 : wheelScaledBlock 100000000 103 4 = 943396 := wheelScaledBlock_step b3 h107
    have b5 : wheelScaledBlock 100000000 103 5 = 943396 := wheelScaledBlock_step b4 h108
    have b6 : wheelScaledBlock 100000000 103 6 = 1869321 := wheelScaledBlock_step b5 h109
    have b7 : wheelScaledBlock 100000000 103 7 = 1869321 := wheelScaledBlock_step b6 h110
    have b8 : wheelScaledBlock 100000000 103 8 = 1869321 := wheelScaledBlock_step b7 h111
    have b9 : wheelScaledBlock 100000000 103 9 = 1869321 := wheelScaledBlock_step b8 h112
    have b10 : wheelScaledBlock 100000000 103 10 = 2762178 := wheelScaledBlock_step b9 h113
    have b11 : wheelScaledBlock 100000000 103 11 = 2762178 := wheelScaledBlock_step b10 h114
    have b12 : wheelScaledBlock 100000000 103 12 = 2762178 := wheelScaledBlock_step b11 h115
    have b13 : wheelScaledBlock 100000000 103 13 = 2762178 := wheelScaledBlock_step b12 h116
    have b14 : wheelScaledBlock 100000000 103 14 = 2762178 := wheelScaledBlock_step b13 h117
    have b15 : wheelScaledBlock 100000000 103 15 = 2762178 := wheelScaledBlock_step b14 h118
    have b16 : wheelScaledBlock 100000000 103 16 = 2762178 := wheelScaledBlock_step b15 h119
    have b17 : wheelScaledBlock 100000000 103 17 = 2762178 := wheelScaledBlock_step b16 h120
    have b18 : wheelScaledBlock 100000000 103 18 = 2762178 := wheelScaledBlock_step b17 h121
    exact b18
  ·
    have h122 : wheelScaledTerm 100000000 122 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h123 : wheelScaledTerm 100000000 123 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h124 : wheelScaledTerm 100000000 124 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h125 : wheelScaledTerm 100000000 125 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h126 : wheelScaledTerm 100000000 126 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h127 : wheelScaledTerm 100000000 127 = 793650 := by
      rw [wheelScaledTerm_of_factors _ _ [127] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h128 : wheelScaledTerm 100000000 128 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 121 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 121 1 = 0 := wheelScaledBlock_step b0 h122
    have b2 : wheelScaledBlock 100000000 121 2 = 0 := wheelScaledBlock_step b1 h123
    have b3 : wheelScaledBlock 100000000 121 3 = 0 := wheelScaledBlock_step b2 h124
    have b4 : wheelScaledBlock 100000000 121 4 = 0 := wheelScaledBlock_step b3 h125
    have b5 : wheelScaledBlock 100000000 121 5 = 0 := wheelScaledBlock_step b4 h126
    have b6 : wheelScaledBlock 100000000 121 6 = 793650 := wheelScaledBlock_step b5 h127
    have b7 : wheelScaledBlock 100000000 121 7 = 793650 := wheelScaledBlock_step b6 h128
    exact b7
  ·
    have h129 : wheelScaledTerm 100000000 129 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h130 : wheelScaledTerm 100000000 130 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h131 : wheelScaledTerm 100000000 131 = 769230 := by
      rw [wheelScaledTerm_of_factors _ _ [131] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h132 : wheelScaledTerm 100000000 132 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h133 : wheelScaledTerm 100000000 133 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h134 : wheelScaledTerm 100000000 134 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h135 : wheelScaledTerm 100000000 135 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h136 : wheelScaledTerm 100000000 136 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h137 : wheelScaledTerm 100000000 137 = 735294 := by
      rw [wheelScaledTerm_of_factors _ _ [137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h138 : wheelScaledTerm 100000000 138 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h139 : wheelScaledTerm 100000000 139 = 724637 := by
      rw [wheelScaledTerm_of_factors _ _ [139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h140 : wheelScaledTerm 100000000 140 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h141 : wheelScaledTerm 100000000 141 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h142 : wheelScaledTerm 100000000 142 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h143 : wheelScaledTerm 100000000 143 = 833333 := by
      rw [wheelScaledTerm_of_factors _ _ [11,13] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have b0 : wheelScaledBlock 100000000 128 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 128 1 = 0 := wheelScaledBlock_step b0 h129
    have b2 : wheelScaledBlock 100000000 128 2 = 0 := wheelScaledBlock_step b1 h130
    have b3 : wheelScaledBlock 100000000 128 3 = 769230 := wheelScaledBlock_step b2 h131
    have b4 : wheelScaledBlock 100000000 128 4 = 769230 := wheelScaledBlock_step b3 h132
    have b5 : wheelScaledBlock 100000000 128 5 = 769230 := wheelScaledBlock_step b4 h133
    have b6 : wheelScaledBlock 100000000 128 6 = 769230 := wheelScaledBlock_step b5 h134
    have b7 : wheelScaledBlock 100000000 128 7 = 769230 := wheelScaledBlock_step b6 h135
    have b8 : wheelScaledBlock 100000000 128 8 = 769230 := wheelScaledBlock_step b7 h136
    have b9 : wheelScaledBlock 100000000 128 9 = 1504524 := wheelScaledBlock_step b8 h137
    have b10 : wheelScaledBlock 100000000 128 10 = 1504524 := wheelScaledBlock_step b9 h138
    have b11 : wheelScaledBlock 100000000 128 11 = 2229161 := wheelScaledBlock_step b10 h139
    have b12 : wheelScaledBlock 100000000 128 12 = 2229161 := wheelScaledBlock_step b11 h140
    have b13 : wheelScaledBlock 100000000 128 13 = 2229161 := wheelScaledBlock_step b12 h141
    have b14 : wheelScaledBlock 100000000 128 14 = 2229161 := wheelScaledBlock_step b13 h142
    have b15 : wheelScaledBlock 100000000 128 15 = 3062494 := wheelScaledBlock_step b14 h143
    exact b15

end Subcubic.Wheel210.Finite
