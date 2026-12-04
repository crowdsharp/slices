import Subcubic.SelbergPrefixPart01

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_03 :
    selbergScaledBlock 100000000 91 5 = 3055554 ∧
    selbergScaledBlock 100000000 96 11 = 6048787 ∧
    selbergScaledBlock 100000000 107 21 = 7429349 ∧
    selbergScaledBlock 100000000 128 1 = 1190476 ∧
    selbergScaledBlock 100000000 129 24 = 7310573 ∧
    selbergScaledBlock 100000000 153 7 = 2435896 ∧
    selbergScaledBlock 100000000 160 17 = 4670730 ∧
    selbergScaledBlock 100000000 177 15 = 3796444 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h92 : selbergScaledTerm 100000000 92 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h93 : selbergScaledTerm 100000000 93 = 1666666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h94 : selbergScaledTerm 100000000 94 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h95 : selbergScaledTerm 100000000 95 = 1388888 := by
      rw [selbergScaledTerm_of_factors _ _ [5,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h96 : selbergScaledTerm 100000000 96 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 91 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 91 1 = 0 := selbergScaledBlock_step b0 h92
    have b2 : selbergScaledBlock 100000000 91 2 = 1666666 := selbergScaledBlock_step b1 h93
    have b3 : selbergScaledBlock 100000000 91 3 = 1666666 := selbergScaledBlock_step b2 h94
    have b4 : selbergScaledBlock 100000000 91 4 = 3055554 := selbergScaledBlock_step b3 h95
    have b5 : selbergScaledBlock 100000000 91 5 = 3055554 := selbergScaledBlock_step b4 h96
    exact b5
  ·
    have h97 : selbergScaledTerm 100000000 97 = 1041666 := by
      rw [selbergScaledTerm_of_factors _ _ [97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h98 : selbergScaledTerm 100000000 98 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h99 : selbergScaledTerm 100000000 99 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h100 : selbergScaledTerm 100000000 100 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h101 : selbergScaledTerm 100000000 101 = 1000000 := by
      rw [selbergScaledTerm_of_factors _ _ [101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h102 : selbergScaledTerm 100000000 102 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h103 : selbergScaledTerm 100000000 103 = 980392 := by
      rw [selbergScaledTerm_of_factors _ _ [103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h104 : selbergScaledTerm 100000000 104 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h105 : selbergScaledTerm 100000000 105 = 2083333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h106 : selbergScaledTerm 100000000 106 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h107 : selbergScaledTerm 100000000 107 = 943396 := by
      rw [selbergScaledTerm_of_factors _ _ [107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 96 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 96 1 = 1041666 := selbergScaledBlock_step b0 h97
    have b2 : selbergScaledBlock 100000000 96 2 = 1041666 := selbergScaledBlock_step b1 h98
    have b3 : selbergScaledBlock 100000000 96 3 = 1041666 := selbergScaledBlock_step b2 h99
    have b4 : selbergScaledBlock 100000000 96 4 = 1041666 := selbergScaledBlock_step b3 h100
    have b5 : selbergScaledBlock 100000000 96 5 = 2041666 := selbergScaledBlock_step b4 h101
    have b6 : selbergScaledBlock 100000000 96 6 = 2041666 := selbergScaledBlock_step b5 h102
    have b7 : selbergScaledBlock 100000000 96 7 = 3022058 := selbergScaledBlock_step b6 h103
    have b8 : selbergScaledBlock 100000000 96 8 = 3022058 := selbergScaledBlock_step b7 h104
    have b9 : selbergScaledBlock 100000000 96 9 = 5105391 := selbergScaledBlock_step b8 h105
    have b10 : selbergScaledBlock 100000000 96 10 = 5105391 := selbergScaledBlock_step b9 h106
    have b11 : selbergScaledBlock 100000000 96 11 = 6048787 := selbergScaledBlock_step b10 h107
    exact b11
  ·
    have h108 : selbergScaledTerm 100000000 108 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h109 : selbergScaledTerm 100000000 109 = 925925 := by
      rw [selbergScaledTerm_of_factors _ _ [109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h110 : selbergScaledTerm 100000000 110 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h111 : selbergScaledTerm 100000000 111 = 1388888 := by
      rw [selbergScaledTerm_of_factors _ _ [3,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h112 : selbergScaledTerm 100000000 112 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h113 : selbergScaledTerm 100000000 113 = 892857 := by
      rw [selbergScaledTerm_of_factors _ _ [113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h114 : selbergScaledTerm 100000000 114 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h115 : selbergScaledTerm 100000000 115 = 1136363 := by
      rw [selbergScaledTerm_of_factors _ _ [5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h116 : selbergScaledTerm 100000000 116 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h117 : selbergScaledTerm 100000000 117 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h118 : selbergScaledTerm 100000000 118 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h119 : selbergScaledTerm 100000000 119 = 1041666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h120 : selbergScaledTerm 100000000 120 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h121 : selbergScaledTerm 100000000 121 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h122 : selbergScaledTerm 100000000 122 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h123 : selbergScaledTerm 100000000 123 = 1250000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h124 : selbergScaledTerm 100000000 124 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h125 : selbergScaledTerm 100000000 125 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h126 : selbergScaledTerm 100000000 126 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h127 : selbergScaledTerm 100000000 127 = 793650 := by
      rw [selbergScaledTerm_of_factors _ _ [127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h128 : selbergScaledTerm 100000000 128 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 107 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 107 1 = 0 := selbergScaledBlock_step b0 h108
    have b2 : selbergScaledBlock 100000000 107 2 = 925925 := selbergScaledBlock_step b1 h109
    have b3 : selbergScaledBlock 100000000 107 3 = 925925 := selbergScaledBlock_step b2 h110
    have b4 : selbergScaledBlock 100000000 107 4 = 2314813 := selbergScaledBlock_step b3 h111
    have b5 : selbergScaledBlock 100000000 107 5 = 2314813 := selbergScaledBlock_step b4 h112
    have b6 : selbergScaledBlock 100000000 107 6 = 3207670 := selbergScaledBlock_step b5 h113
    have b7 : selbergScaledBlock 100000000 107 7 = 3207670 := selbergScaledBlock_step b6 h114
    have b8 : selbergScaledBlock 100000000 107 8 = 4344033 := selbergScaledBlock_step b7 h115
    have b9 : selbergScaledBlock 100000000 107 9 = 4344033 := selbergScaledBlock_step b8 h116
    have b10 : selbergScaledBlock 100000000 107 10 = 4344033 := selbergScaledBlock_step b9 h117
    have b11 : selbergScaledBlock 100000000 107 11 = 4344033 := selbergScaledBlock_step b10 h118
    have b12 : selbergScaledBlock 100000000 107 12 = 5385699 := selbergScaledBlock_step b11 h119
    have b13 : selbergScaledBlock 100000000 107 13 = 5385699 := selbergScaledBlock_step b12 h120
    have b14 : selbergScaledBlock 100000000 107 14 = 5385699 := selbergScaledBlock_step b13 h121
    have b15 : selbergScaledBlock 100000000 107 15 = 5385699 := selbergScaledBlock_step b14 h122
    have b16 : selbergScaledBlock 100000000 107 16 = 6635699 := selbergScaledBlock_step b15 h123
    have b17 : selbergScaledBlock 100000000 107 17 = 6635699 := selbergScaledBlock_step b16 h124
    have b18 : selbergScaledBlock 100000000 107 18 = 6635699 := selbergScaledBlock_step b17 h125
    have b19 : selbergScaledBlock 100000000 107 19 = 6635699 := selbergScaledBlock_step b18 h126
    have b20 : selbergScaledBlock 100000000 107 20 = 7429349 := selbergScaledBlock_step b19 h127
    have b21 : selbergScaledBlock 100000000 107 21 = 7429349 := selbergScaledBlock_step b20 h128
    exact b21
  ·
    have h129 : selbergScaledTerm 100000000 129 = 1190476 := by
      rw [selbergScaledTerm_of_factors _ _ [3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 128 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 128 1 = 1190476 := selbergScaledBlock_step b0 h129
    exact b1
  ·
    have h130 : selbergScaledTerm 100000000 130 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h131 : selbergScaledTerm 100000000 131 = 769230 := by
      rw [selbergScaledTerm_of_factors _ _ [131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h132 : selbergScaledTerm 100000000 132 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h133 : selbergScaledTerm 100000000 133 = 925925 := by
      rw [selbergScaledTerm_of_factors _ _ [7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h134 : selbergScaledTerm 100000000 134 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h135 : selbergScaledTerm 100000000 135 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h136 : selbergScaledTerm 100000000 136 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h137 : selbergScaledTerm 100000000 137 = 735294 := by
      rw [selbergScaledTerm_of_factors _ _ [137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h138 : selbergScaledTerm 100000000 138 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h139 : selbergScaledTerm 100000000 139 = 724637 := by
      rw [selbergScaledTerm_of_factors _ _ [139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h140 : selbergScaledTerm 100000000 140 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h141 : selbergScaledTerm 100000000 141 = 1086956 := by
      rw [selbergScaledTerm_of_factors _ _ [3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h142 : selbergScaledTerm 100000000 142 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h143 : selbergScaledTerm 100000000 143 = 833333 := by
      rw [selbergScaledTerm_of_factors _ _ [11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h144 : selbergScaledTerm 100000000 144 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h145 : selbergScaledTerm 100000000 145 = 892857 := by
      rw [selbergScaledTerm_of_factors _ _ [5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h146 : selbergScaledTerm 100000000 146 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h147 : selbergScaledTerm 100000000 147 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h148 : selbergScaledTerm 100000000 148 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h149 : selbergScaledTerm 100000000 149 = 675675 := by
      rw [selbergScaledTerm_of_factors _ _ [149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h150 : selbergScaledTerm 100000000 150 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h151 : selbergScaledTerm 100000000 151 = 666666 := by
      rw [selbergScaledTerm_of_factors _ _ [151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h152 : selbergScaledTerm 100000000 152 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h153 : selbergScaledTerm 100000000 153 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 129 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 129 1 = 0 := selbergScaledBlock_step b0 h130
    have b2 : selbergScaledBlock 100000000 129 2 = 769230 := selbergScaledBlock_step b1 h131
    have b3 : selbergScaledBlock 100000000 129 3 = 769230 := selbergScaledBlock_step b2 h132
    have b4 : selbergScaledBlock 100000000 129 4 = 1695155 := selbergScaledBlock_step b3 h133
    have b5 : selbergScaledBlock 100000000 129 5 = 1695155 := selbergScaledBlock_step b4 h134
    have b6 : selbergScaledBlock 100000000 129 6 = 1695155 := selbergScaledBlock_step b5 h135
    have b7 : selbergScaledBlock 100000000 129 7 = 1695155 := selbergScaledBlock_step b6 h136
    have b8 : selbergScaledBlock 100000000 129 8 = 2430449 := selbergScaledBlock_step b7 h137
    have b9 : selbergScaledBlock 100000000 129 9 = 2430449 := selbergScaledBlock_step b8 h138
    have b10 : selbergScaledBlock 100000000 129 10 = 3155086 := selbergScaledBlock_step b9 h139
    have b11 : selbergScaledBlock 100000000 129 11 = 3155086 := selbergScaledBlock_step b10 h140
    have b12 : selbergScaledBlock 100000000 129 12 = 4242042 := selbergScaledBlock_step b11 h141
    have b13 : selbergScaledBlock 100000000 129 13 = 4242042 := selbergScaledBlock_step b12 h142
    have b14 : selbergScaledBlock 100000000 129 14 = 5075375 := selbergScaledBlock_step b13 h143
    have b15 : selbergScaledBlock 100000000 129 15 = 5075375 := selbergScaledBlock_step b14 h144
    have b16 : selbergScaledBlock 100000000 129 16 = 5968232 := selbergScaledBlock_step b15 h145
    have b17 : selbergScaledBlock 100000000 129 17 = 5968232 := selbergScaledBlock_step b16 h146
    have b18 : selbergScaledBlock 100000000 129 18 = 5968232 := selbergScaledBlock_step b17 h147
    have b19 : selbergScaledBlock 100000000 129 19 = 5968232 := selbergScaledBlock_step b18 h148
    have b20 : selbergScaledBlock 100000000 129 20 = 6643907 := selbergScaledBlock_step b19 h149
    have b21 : selbergScaledBlock 100000000 129 21 = 6643907 := selbergScaledBlock_step b20 h150
    have b22 : selbergScaledBlock 100000000 129 22 = 7310573 := selbergScaledBlock_step b21 h151
    have b23 : selbergScaledBlock 100000000 129 23 = 7310573 := selbergScaledBlock_step b22 h152
    have b24 : selbergScaledBlock 100000000 129 24 = 7310573 := selbergScaledBlock_step b23 h153
    exact b24
  ·
    have h154 : selbergScaledTerm 100000000 154 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h155 : selbergScaledTerm 100000000 155 = 833333 := by
      rw [selbergScaledTerm_of_factors _ _ [5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h156 : selbergScaledTerm 100000000 156 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h157 : selbergScaledTerm 100000000 157 = 641025 := by
      rw [selbergScaledTerm_of_factors _ _ [157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h158 : selbergScaledTerm 100000000 158 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h159 : selbergScaledTerm 100000000 159 = 961538 := by
      rw [selbergScaledTerm_of_factors _ _ [3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h160 : selbergScaledTerm 100000000 160 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 153 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 153 1 = 0 := selbergScaledBlock_step b0 h154
    have b2 : selbergScaledBlock 100000000 153 2 = 833333 := selbergScaledBlock_step b1 h155
    have b3 : selbergScaledBlock 100000000 153 3 = 833333 := selbergScaledBlock_step b2 h156
    have b4 : selbergScaledBlock 100000000 153 4 = 1474358 := selbergScaledBlock_step b3 h157
    have b5 : selbergScaledBlock 100000000 153 5 = 1474358 := selbergScaledBlock_step b4 h158
    have b6 : selbergScaledBlock 100000000 153 6 = 2435896 := selbergScaledBlock_step b5 h159
    have b7 : selbergScaledBlock 100000000 153 7 = 2435896 := selbergScaledBlock_step b6 h160
    exact b7
  ·
    have h161 : selbergScaledTerm 100000000 161 = 757575 := by
      rw [selbergScaledTerm_of_factors _ _ [7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h162 : selbergScaledTerm 100000000 162 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h163 : selbergScaledTerm 100000000 163 = 617283 := by
      rw [selbergScaledTerm_of_factors _ _ [163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h164 : selbergScaledTerm 100000000 164 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h165 : selbergScaledTerm 100000000 165 = 1250000 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h166 : selbergScaledTerm 100000000 166 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h167 : selbergScaledTerm 100000000 167 = 602409 := by
      rw [selbergScaledTerm_of_factors _ _ [167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h168 : selbergScaledTerm 100000000 168 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h169 : selbergScaledTerm 100000000 169 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h170 : selbergScaledTerm 100000000 170 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h171 : selbergScaledTerm 100000000 171 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h172 : selbergScaledTerm 100000000 172 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h173 : selbergScaledTerm 100000000 173 = 581395 := by
      rw [selbergScaledTerm_of_factors _ _ [173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h174 : selbergScaledTerm 100000000 174 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h175 : selbergScaledTerm 100000000 175 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h176 : selbergScaledTerm 100000000 176 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h177 : selbergScaledTerm 100000000 177 = 862068 := by
      rw [selbergScaledTerm_of_factors _ _ [3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have b0 : selbergScaledBlock 100000000 160 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 160 1 = 757575 := selbergScaledBlock_step b0 h161
    have b2 : selbergScaledBlock 100000000 160 2 = 757575 := selbergScaledBlock_step b1 h162
    have b3 : selbergScaledBlock 100000000 160 3 = 1374858 := selbergScaledBlock_step b2 h163
    have b4 : selbergScaledBlock 100000000 160 4 = 1374858 := selbergScaledBlock_step b3 h164
    have b5 : selbergScaledBlock 100000000 160 5 = 2624858 := selbergScaledBlock_step b4 h165
    have b6 : selbergScaledBlock 100000000 160 6 = 2624858 := selbergScaledBlock_step b5 h166
    have b7 : selbergScaledBlock 100000000 160 7 = 3227267 := selbergScaledBlock_step b6 h167
    have b8 : selbergScaledBlock 100000000 160 8 = 3227267 := selbergScaledBlock_step b7 h168
    have b9 : selbergScaledBlock 100000000 160 9 = 3227267 := selbergScaledBlock_step b8 h169
    have b10 : selbergScaledBlock 100000000 160 10 = 3227267 := selbergScaledBlock_step b9 h170
    have b11 : selbergScaledBlock 100000000 160 11 = 3227267 := selbergScaledBlock_step b10 h171
    have b12 : selbergScaledBlock 100000000 160 12 = 3227267 := selbergScaledBlock_step b11 h172
    have b13 : selbergScaledBlock 100000000 160 13 = 3808662 := selbergScaledBlock_step b12 h173
    have b14 : selbergScaledBlock 100000000 160 14 = 3808662 := selbergScaledBlock_step b13 h174
    have b15 : selbergScaledBlock 100000000 160 15 = 3808662 := selbergScaledBlock_step b14 h175
    have b16 : selbergScaledBlock 100000000 160 16 = 3808662 := selbergScaledBlock_step b15 h176
    have b17 : selbergScaledBlock 100000000 160 17 = 4670730 := selbergScaledBlock_step b16 h177
    exact b17
  ·
    have h178 : selbergScaledTerm 100000000 178 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h179 : selbergScaledTerm 100000000 179 = 561797 := by
      rw [selbergScaledTerm_of_factors _ _ [179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h180 : selbergScaledTerm 100000000 180 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h181 : selbergScaledTerm 100000000 181 = 555555 := by
      rw [selbergScaledTerm_of_factors _ _ [181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h182 : selbergScaledTerm 100000000 182 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h183 : selbergScaledTerm 100000000 183 = 833333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h184 : selbergScaledTerm 100000000 184 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h185 : selbergScaledTerm 100000000 185 = 694444 := by
      rw [selbergScaledTerm_of_factors _ _ [5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h186 : selbergScaledTerm 100000000 186 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h187 : selbergScaledTerm 100000000 187 = 625000 := by
      rw [selbergScaledTerm_of_factors _ _ [11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h188 : selbergScaledTerm 100000000 188 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h189 : selbergScaledTerm 100000000 189 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h190 : selbergScaledTerm 100000000 190 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h191 : selbergScaledTerm 100000000 191 = 526315 := by
      rw [selbergScaledTerm_of_factors _ _ [191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h192 : selbergScaledTerm 100000000 192 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 177 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 177 1 = 0 := selbergScaledBlock_step b0 h178
    have b2 : selbergScaledBlock 100000000 177 2 = 561797 := selbergScaledBlock_step b1 h179
    have b3 : selbergScaledBlock 100000000 177 3 = 561797 := selbergScaledBlock_step b2 h180
    have b4 : selbergScaledBlock 100000000 177 4 = 1117352 := selbergScaledBlock_step b3 h181
    have b5 : selbergScaledBlock 100000000 177 5 = 1117352 := selbergScaledBlock_step b4 h182
    have b6 : selbergScaledBlock 100000000 177 6 = 1950685 := selbergScaledBlock_step b5 h183
    have b7 : selbergScaledBlock 100000000 177 7 = 1950685 := selbergScaledBlock_step b6 h184
    have b8 : selbergScaledBlock 100000000 177 8 = 2645129 := selbergScaledBlock_step b7 h185
    have b9 : selbergScaledBlock 100000000 177 9 = 2645129 := selbergScaledBlock_step b8 h186
    have b10 : selbergScaledBlock 100000000 177 10 = 3270129 := selbergScaledBlock_step b9 h187
    have b11 : selbergScaledBlock 100000000 177 11 = 3270129 := selbergScaledBlock_step b10 h188
    have b12 : selbergScaledBlock 100000000 177 12 = 3270129 := selbergScaledBlock_step b11 h189
    have b13 : selbergScaledBlock 100000000 177 13 = 3270129 := selbergScaledBlock_step b12 h190
    have b14 : selbergScaledBlock 100000000 177 14 = 3796444 := selbergScaledBlock_step b13 h191
    have b15 : selbergScaledBlock 100000000 177 15 = 3796444 := selbergScaledBlock_step b14 h192
    exact b15

end Subcubic.SelbergFinite
