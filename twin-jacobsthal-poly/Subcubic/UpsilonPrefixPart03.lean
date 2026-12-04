import Subcubic.UpsilonPrefixPart01

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_03 :
    upsilonUpperBlock 100000000 128 4 = 311062272 ∧
    upsilonUpperBlock 100000000 132 28 = 1532137001 ∧
    upsilonUpperBlock 100000000 160 12 = 707893935 ∧
    upsilonUpperBlock 100000000 172 20 = 1111346685 ∧
    upsilonUpperBlock 100000000 192 28 = 2104410568 ∧
    upsilonUpperBlock 100000000 220 4 = 232150902 ∧
    upsilonUpperBlock 100000000 224 32 = 2089664608 ∧
    upsilonUpperBlock 100000000 256 26 = 1416637083 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h129 : upsilonUpperTerm 100000000 129 = 209523810 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h130 : upsilonUpperTerm 100000000 130 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h131 : upsilonUpperTerm 100000000 131 = 101538462 := by
      rw [upsilonUpperTerm_of_factors _ _ [131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h132 : upsilonUpperTerm 100000000 132 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 128 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 128 1 = 209523810 := upsilonUpperBlock_step b0 h129
    have b2 : upsilonUpperBlock 100000000 128 2 = 209523810 := upsilonUpperBlock_step b1 h130
    have b3 : upsilonUpperBlock 100000000 128 3 = 311062272 := upsilonUpperBlock_step b2 h131
    have b4 : upsilonUpperBlock 100000000 128 4 = 311062272 := upsilonUpperBlock_step b3 h132
    exact b4
  ·
    have h133 : upsilonUpperTerm 100000000 133 = 148148149 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h134 : upsilonUpperTerm 100000000 134 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h135 : upsilonUpperTerm 100000000 135 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h136 : upsilonUpperTerm 100000000 136 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h137 : upsilonUpperTerm 100000000 137 = 101470589 := by
      rw [upsilonUpperTerm_of_factors _ _ [137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h138 : upsilonUpperTerm 100000000 138 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h139 : upsilonUpperTerm 100000000 139 = 101449276 := by
      rw [upsilonUpperTerm_of_factors _ _ [139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h140 : upsilonUpperTerm 100000000 140 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h141 : upsilonUpperTerm 100000000 141 = 208695653 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h142 : upsilonUpperTerm 100000000 142 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h143 : upsilonUpperTerm 100000000 143 = 140000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h144 : upsilonUpperTerm 100000000 144 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h145 : upsilonUpperTerm 100000000 145 = 160714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h146 : upsilonUpperTerm 100000000 146 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h147 : upsilonUpperTerm 100000000 147 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h148 : upsilonUpperTerm 100000000 148 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h149 : upsilonUpperTerm 100000000 149 = 101351352 := by
      rw [upsilonUpperTerm_of_factors _ _ [149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h150 : upsilonUpperTerm 100000000 150 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h151 : upsilonUpperTerm 100000000 151 = 101333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h152 : upsilonUpperTerm 100000000 152 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h153 : upsilonUpperTerm 100000000 153 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h154 : upsilonUpperTerm 100000000 154 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h155 : upsilonUpperTerm 100000000 155 = 160000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h156 : upsilonUpperTerm 100000000 156 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h157 : upsilonUpperTerm 100000000 157 = 101282052 := by
      rw [upsilonUpperTerm_of_factors _ _ [157] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h158 : upsilonUpperTerm 100000000 158 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h159 : upsilonUpperTerm 100000000 159 = 207692308 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h160 : upsilonUpperTerm 100000000 160 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 132 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 132 1 = 148148149 := upsilonUpperBlock_step b0 h133
    have b2 : upsilonUpperBlock 100000000 132 2 = 148148149 := upsilonUpperBlock_step b1 h134
    have b3 : upsilonUpperBlock 100000000 132 3 = 148148149 := upsilonUpperBlock_step b2 h135
    have b4 : upsilonUpperBlock 100000000 132 4 = 148148149 := upsilonUpperBlock_step b3 h136
    have b5 : upsilonUpperBlock 100000000 132 5 = 249618738 := upsilonUpperBlock_step b4 h137
    have b6 : upsilonUpperBlock 100000000 132 6 = 249618738 := upsilonUpperBlock_step b5 h138
    have b7 : upsilonUpperBlock 100000000 132 7 = 351068014 := upsilonUpperBlock_step b6 h139
    have b8 : upsilonUpperBlock 100000000 132 8 = 351068014 := upsilonUpperBlock_step b7 h140
    have b9 : upsilonUpperBlock 100000000 132 9 = 559763667 := upsilonUpperBlock_step b8 h141
    have b10 : upsilonUpperBlock 100000000 132 10 = 559763667 := upsilonUpperBlock_step b9 h142
    have b11 : upsilonUpperBlock 100000000 132 11 = 699763668 := upsilonUpperBlock_step b10 h143
    have b12 : upsilonUpperBlock 100000000 132 12 = 699763668 := upsilonUpperBlock_step b11 h144
    have b13 : upsilonUpperBlock 100000000 132 13 = 860477954 := upsilonUpperBlock_step b12 h145
    have b14 : upsilonUpperBlock 100000000 132 14 = 860477954 := upsilonUpperBlock_step b13 h146
    have b15 : upsilonUpperBlock 100000000 132 15 = 860477954 := upsilonUpperBlock_step b14 h147
    have b16 : upsilonUpperBlock 100000000 132 16 = 860477954 := upsilonUpperBlock_step b15 h148
    have b17 : upsilonUpperBlock 100000000 132 17 = 961829306 := upsilonUpperBlock_step b16 h149
    have b18 : upsilonUpperBlock 100000000 132 18 = 961829306 := upsilonUpperBlock_step b17 h150
    have b19 : upsilonUpperBlock 100000000 132 19 = 1063162640 := upsilonUpperBlock_step b18 h151
    have b20 : upsilonUpperBlock 100000000 132 20 = 1063162640 := upsilonUpperBlock_step b19 h152
    have b21 : upsilonUpperBlock 100000000 132 21 = 1063162640 := upsilonUpperBlock_step b20 h153
    have b22 : upsilonUpperBlock 100000000 132 22 = 1063162640 := upsilonUpperBlock_step b21 h154
    have b23 : upsilonUpperBlock 100000000 132 23 = 1223162641 := upsilonUpperBlock_step b22 h155
    have b24 : upsilonUpperBlock 100000000 132 24 = 1223162641 := upsilonUpperBlock_step b23 h156
    have b25 : upsilonUpperBlock 100000000 132 25 = 1324444693 := upsilonUpperBlock_step b24 h157
    have b26 : upsilonUpperBlock 100000000 132 26 = 1324444693 := upsilonUpperBlock_step b25 h158
    have b27 : upsilonUpperBlock 100000000 132 27 = 1532137001 := upsilonUpperBlock_step b26 h159
    have b28 : upsilonUpperBlock 100000000 132 28 = 1532137001 := upsilonUpperBlock_step b27 h160
    exact b28
  ·
    have h161 : upsilonUpperTerm 100000000 161 = 145454546 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h162 : upsilonUpperTerm 100000000 162 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h163 : upsilonUpperTerm 100000000 163 = 101234568 := by
      rw [upsilonUpperTerm_of_factors _ _ [163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h164 : upsilonUpperTerm 100000000 164 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h165 : upsilonUpperTerm 100000000 165 = 360000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h166 : upsilonUpperTerm 100000000 166 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h167 : upsilonUpperTerm 100000000 167 = 101204820 := by
      rw [upsilonUpperTerm_of_factors _ _ [167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h168 : upsilonUpperTerm 100000000 168 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h169 : upsilonUpperTerm 100000000 169 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h170 : upsilonUpperTerm 100000000 170 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h171 : upsilonUpperTerm 100000000 171 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h172 : upsilonUpperTerm 100000000 172 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 160 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 160 1 = 145454546 := upsilonUpperBlock_step b0 h161
    have b2 : upsilonUpperBlock 100000000 160 2 = 145454546 := upsilonUpperBlock_step b1 h162
    have b3 : upsilonUpperBlock 100000000 160 3 = 246689114 := upsilonUpperBlock_step b2 h163
    have b4 : upsilonUpperBlock 100000000 160 4 = 246689114 := upsilonUpperBlock_step b3 h164
    have b5 : upsilonUpperBlock 100000000 160 5 = 606689115 := upsilonUpperBlock_step b4 h165
    have b6 : upsilonUpperBlock 100000000 160 6 = 606689115 := upsilonUpperBlock_step b5 h166
    have b7 : upsilonUpperBlock 100000000 160 7 = 707893935 := upsilonUpperBlock_step b6 h167
    have b8 : upsilonUpperBlock 100000000 160 8 = 707893935 := upsilonUpperBlock_step b7 h168
    have b9 : upsilonUpperBlock 100000000 160 9 = 707893935 := upsilonUpperBlock_step b8 h169
    have b10 : upsilonUpperBlock 100000000 160 10 = 707893935 := upsilonUpperBlock_step b9 h170
    have b11 : upsilonUpperBlock 100000000 160 11 = 707893935 := upsilonUpperBlock_step b10 h171
    have b12 : upsilonUpperBlock 100000000 160 12 = 707893935 := upsilonUpperBlock_step b11 h172
    exact b12
  ·
    have h173 : upsilonUpperTerm 100000000 173 = 101162791 := by
      rw [upsilonUpperTerm_of_factors _ _ [173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h174 : upsilonUpperTerm 100000000 174 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h175 : upsilonUpperTerm 100000000 175 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h176 : upsilonUpperTerm 100000000 176 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h177 : upsilonUpperTerm 100000000 177 = 206896552 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h178 : upsilonUpperTerm 100000000 178 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h179 : upsilonUpperTerm 100000000 179 = 101123596 := by
      rw [upsilonUpperTerm_of_factors _ _ [179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h180 : upsilonUpperTerm 100000000 180 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h181 : upsilonUpperTerm 100000000 181 = 101111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h182 : upsilonUpperTerm 100000000 182 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h183 : upsilonUpperTerm 100000000 183 = 206666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h184 : upsilonUpperTerm 100000000 184 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h185 : upsilonUpperTerm 100000000 185 = 158333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h186 : upsilonUpperTerm 100000000 186 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h187 : upsilonUpperTerm 100000000 187 = 135000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h188 : upsilonUpperTerm 100000000 188 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h189 : upsilonUpperTerm 100000000 189 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h190 : upsilonUpperTerm 100000000 190 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h191 : upsilonUpperTerm 100000000 191 = 101052632 := by
      rw [upsilonUpperTerm_of_factors _ _ [191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h192 : upsilonUpperTerm 100000000 192 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 172 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 172 1 = 101162791 := upsilonUpperBlock_step b0 h173
    have b2 : upsilonUpperBlock 100000000 172 2 = 101162791 := upsilonUpperBlock_step b1 h174
    have b3 : upsilonUpperBlock 100000000 172 3 = 101162791 := upsilonUpperBlock_step b2 h175
    have b4 : upsilonUpperBlock 100000000 172 4 = 101162791 := upsilonUpperBlock_step b3 h176
    have b5 : upsilonUpperBlock 100000000 172 5 = 308059343 := upsilonUpperBlock_step b4 h177
    have b6 : upsilonUpperBlock 100000000 172 6 = 308059343 := upsilonUpperBlock_step b5 h178
    have b7 : upsilonUpperBlock 100000000 172 7 = 409182939 := upsilonUpperBlock_step b6 h179
    have b8 : upsilonUpperBlock 100000000 172 8 = 409182939 := upsilonUpperBlock_step b7 h180
    have b9 : upsilonUpperBlock 100000000 172 9 = 510294051 := upsilonUpperBlock_step b8 h181
    have b10 : upsilonUpperBlock 100000000 172 10 = 510294051 := upsilonUpperBlock_step b9 h182
    have b11 : upsilonUpperBlock 100000000 172 11 = 716960718 := upsilonUpperBlock_step b10 h183
    have b12 : upsilonUpperBlock 100000000 172 12 = 716960718 := upsilonUpperBlock_step b11 h184
    have b13 : upsilonUpperBlock 100000000 172 13 = 875294052 := upsilonUpperBlock_step b12 h185
    have b14 : upsilonUpperBlock 100000000 172 14 = 875294052 := upsilonUpperBlock_step b13 h186
    have b15 : upsilonUpperBlock 100000000 172 15 = 1010294053 := upsilonUpperBlock_step b14 h187
    have b16 : upsilonUpperBlock 100000000 172 16 = 1010294053 := upsilonUpperBlock_step b15 h188
    have b17 : upsilonUpperBlock 100000000 172 17 = 1010294053 := upsilonUpperBlock_step b16 h189
    have b18 : upsilonUpperBlock 100000000 172 18 = 1010294053 := upsilonUpperBlock_step b17 h190
    have b19 : upsilonUpperBlock 100000000 172 19 = 1111346685 := upsilonUpperBlock_step b18 h191
    have b20 : upsilonUpperBlock 100000000 172 20 = 1111346685 := upsilonUpperBlock_step b19 h192
    exact b20
  ·
    have h193 : upsilonUpperTerm 100000000 193 = 101041667 := by
      rw [upsilonUpperTerm_of_factors _ _ [193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h194 : upsilonUpperTerm 100000000 194 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h195 : upsilonUpperTerm 100000000 195 = 350000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h196 : upsilonUpperTerm 100000000 196 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h197 : upsilonUpperTerm 100000000 197 = 101020409 := by
      rw [upsilonUpperTerm_of_factors _ _ [197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h198 : upsilonUpperTerm 100000000 198 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h199 : upsilonUpperTerm 100000000 199 = 101010102 := by
      rw [upsilonUpperTerm_of_factors _ _ [199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h200 : upsilonUpperTerm 100000000 200 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h201 : upsilonUpperTerm 100000000 201 = 206060607 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h202 : upsilonUpperTerm 100000000 202 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h203 : upsilonUpperTerm 100000000 203 = 142857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h204 : upsilonUpperTerm 100000000 204 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h205 : upsilonUpperTerm 100000000 205 = 157500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h206 : upsilonUpperTerm 100000000 206 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h207 : upsilonUpperTerm 100000000 207 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h208 : upsilonUpperTerm 100000000 208 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h209 : upsilonUpperTerm 100000000 209 = 133333334 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h210 : upsilonUpperTerm 100000000 210 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h211 : upsilonUpperTerm 100000000 211 = 100952381 := by
      rw [upsilonUpperTerm_of_factors _ _ [211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h212 : upsilonUpperTerm 100000000 212 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h213 : upsilonUpperTerm 100000000 213 = 205714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h214 : upsilonUpperTerm 100000000 214 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h215 : upsilonUpperTerm 100000000 215 = 157142858 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h216 : upsilonUpperTerm 100000000 216 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h217 : upsilonUpperTerm 100000000 217 = 142222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h218 : upsilonUpperTerm 100000000 218 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h219 : upsilonUpperTerm 100000000 219 = 205555556 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h220 : upsilonUpperTerm 100000000 220 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 192 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 192 1 = 101041667 := upsilonUpperBlock_step b0 h193
    have b2 : upsilonUpperBlock 100000000 192 2 = 101041667 := upsilonUpperBlock_step b1 h194
    have b3 : upsilonUpperBlock 100000000 192 3 = 451041668 := upsilonUpperBlock_step b2 h195
    have b4 : upsilonUpperBlock 100000000 192 4 = 451041668 := upsilonUpperBlock_step b3 h196
    have b5 : upsilonUpperBlock 100000000 192 5 = 552062077 := upsilonUpperBlock_step b4 h197
    have b6 : upsilonUpperBlock 100000000 192 6 = 552062077 := upsilonUpperBlock_step b5 h198
    have b7 : upsilonUpperBlock 100000000 192 7 = 653072179 := upsilonUpperBlock_step b6 h199
    have b8 : upsilonUpperBlock 100000000 192 8 = 653072179 := upsilonUpperBlock_step b7 h200
    have b9 : upsilonUpperBlock 100000000 192 9 = 859132786 := upsilonUpperBlock_step b8 h201
    have b10 : upsilonUpperBlock 100000000 192 10 = 859132786 := upsilonUpperBlock_step b9 h202
    have b11 : upsilonUpperBlock 100000000 192 11 = 1001989929 := upsilonUpperBlock_step b10 h203
    have b12 : upsilonUpperBlock 100000000 192 12 = 1001989929 := upsilonUpperBlock_step b11 h204
    have b13 : upsilonUpperBlock 100000000 192 13 = 1159489930 := upsilonUpperBlock_step b12 h205
    have b14 : upsilonUpperBlock 100000000 192 14 = 1159489930 := upsilonUpperBlock_step b13 h206
    have b15 : upsilonUpperBlock 100000000 192 15 = 1159489930 := upsilonUpperBlock_step b14 h207
    have b16 : upsilonUpperBlock 100000000 192 16 = 1159489930 := upsilonUpperBlock_step b15 h208
    have b17 : upsilonUpperBlock 100000000 192 17 = 1292823264 := upsilonUpperBlock_step b16 h209
    have b18 : upsilonUpperBlock 100000000 192 18 = 1292823264 := upsilonUpperBlock_step b17 h210
    have b19 : upsilonUpperBlock 100000000 192 19 = 1393775645 := upsilonUpperBlock_step b18 h211
    have b20 : upsilonUpperBlock 100000000 192 20 = 1393775645 := upsilonUpperBlock_step b19 h212
    have b21 : upsilonUpperBlock 100000000 192 21 = 1599489931 := upsilonUpperBlock_step b20 h213
    have b22 : upsilonUpperBlock 100000000 192 22 = 1599489931 := upsilonUpperBlock_step b21 h214
    have b23 : upsilonUpperBlock 100000000 192 23 = 1756632789 := upsilonUpperBlock_step b22 h215
    have b24 : upsilonUpperBlock 100000000 192 24 = 1756632789 := upsilonUpperBlock_step b23 h216
    have b25 : upsilonUpperBlock 100000000 192 25 = 1898855012 := upsilonUpperBlock_step b24 h217
    have b26 : upsilonUpperBlock 100000000 192 26 = 1898855012 := upsilonUpperBlock_step b25 h218
    have b27 : upsilonUpperBlock 100000000 192 27 = 2104410568 := upsilonUpperBlock_step b26 h219
    have b28 : upsilonUpperBlock 100000000 192 28 = 2104410568 := upsilonUpperBlock_step b27 h220
    exact b28
  ·
    have h221 : upsilonUpperTerm 100000000 221 = 131250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h222 : upsilonUpperTerm 100000000 222 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h223 : upsilonUpperTerm 100000000 223 = 100900901 := by
      rw [upsilonUpperTerm_of_factors _ _ [223] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h224 : upsilonUpperTerm 100000000 224 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 220 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 220 1 = 131250001 := upsilonUpperBlock_step b0 h221
    have b2 : upsilonUpperBlock 100000000 220 2 = 131250001 := upsilonUpperBlock_step b1 h222
    have b3 : upsilonUpperBlock 100000000 220 3 = 232150902 := upsilonUpperBlock_step b2 h223
    have b4 : upsilonUpperBlock 100000000 220 4 = 232150902 := upsilonUpperBlock_step b3 h224
    exact b4
  ·
    have h225 : upsilonUpperTerm 100000000 225 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h226 : upsilonUpperTerm 100000000 226 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h227 : upsilonUpperTerm 100000000 227 = 100884956 := by
      rw [upsilonUpperTerm_of_factors _ _ [227] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h228 : upsilonUpperTerm 100000000 228 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h229 : upsilonUpperTerm 100000000 229 = 100877193 := by
      rw [upsilonUpperTerm_of_factors _ _ [229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h230 : upsilonUpperTerm 100000000 230 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h231 : upsilonUpperTerm 100000000 231 = 320000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h232 : upsilonUpperTerm 100000000 232 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h233 : upsilonUpperTerm 100000000 233 = 100862069 := by
      rw [upsilonUpperTerm_of_factors _ _ [233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h234 : upsilonUpperTerm 100000000 234 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h235 : upsilonUpperTerm 100000000 235 = 156521740 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h236 : upsilonUpperTerm 100000000 236 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h237 : upsilonUpperTerm 100000000 237 = 205128206 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h238 : upsilonUpperTerm 100000000 238 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h239 : upsilonUpperTerm 100000000 239 = 100840337 := by
      rw [upsilonUpperTerm_of_factors _ _ [239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h240 : upsilonUpperTerm 100000000 240 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h241 : upsilonUpperTerm 100000000 241 = 100833334 := by
      rw [upsilonUpperTerm_of_factors _ _ [241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h242 : upsilonUpperTerm 100000000 242 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h243 : upsilonUpperTerm 100000000 243 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h244 : upsilonUpperTerm 100000000 244 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h245 : upsilonUpperTerm 100000000 245 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h246 : upsilonUpperTerm 100000000 246 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h247 : upsilonUpperTerm 100000000 247 = 129629630 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h248 : upsilonUpperTerm 100000000 248 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h249 : upsilonUpperTerm 100000000 249 = 204878049 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h250 : upsilonUpperTerm 100000000 250 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h251 : upsilonUpperTerm 100000000 251 = 100800001 := by
      rw [upsilonUpperTerm_of_factors _ _ [251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h252 : upsilonUpperTerm 100000000 252 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h253 : upsilonUpperTerm 100000000 253 = 130909091 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h254 : upsilonUpperTerm 100000000 254 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h255 : upsilonUpperTerm 100000000 255 = 337500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h256 : upsilonUpperTerm 100000000 256 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 224 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 224 1 = 0 := upsilonUpperBlock_step b0 h225
    have b2 : upsilonUpperBlock 100000000 224 2 = 0 := upsilonUpperBlock_step b1 h226
    have b3 : upsilonUpperBlock 100000000 224 3 = 100884956 := upsilonUpperBlock_step b2 h227
    have b4 : upsilonUpperBlock 100000000 224 4 = 100884956 := upsilonUpperBlock_step b3 h228
    have b5 : upsilonUpperBlock 100000000 224 5 = 201762149 := upsilonUpperBlock_step b4 h229
    have b6 : upsilonUpperBlock 100000000 224 6 = 201762149 := upsilonUpperBlock_step b5 h230
    have b7 : upsilonUpperBlock 100000000 224 7 = 521762150 := upsilonUpperBlock_step b6 h231
    have b8 : upsilonUpperBlock 100000000 224 8 = 521762150 := upsilonUpperBlock_step b7 h232
    have b9 : upsilonUpperBlock 100000000 224 9 = 622624219 := upsilonUpperBlock_step b8 h233
    have b10 : upsilonUpperBlock 100000000 224 10 = 622624219 := upsilonUpperBlock_step b9 h234
    have b11 : upsilonUpperBlock 100000000 224 11 = 779145959 := upsilonUpperBlock_step b10 h235
    have b12 : upsilonUpperBlock 100000000 224 12 = 779145959 := upsilonUpperBlock_step b11 h236
    have b13 : upsilonUpperBlock 100000000 224 13 = 984274165 := upsilonUpperBlock_step b12 h237
    have b14 : upsilonUpperBlock 100000000 224 14 = 984274165 := upsilonUpperBlock_step b13 h238
    have b15 : upsilonUpperBlock 100000000 224 15 = 1085114502 := upsilonUpperBlock_step b14 h239
    have b16 : upsilonUpperBlock 100000000 224 16 = 1085114502 := upsilonUpperBlock_step b15 h240
    have b17 : upsilonUpperBlock 100000000 224 17 = 1185947836 := upsilonUpperBlock_step b16 h241
    have b18 : upsilonUpperBlock 100000000 224 18 = 1185947836 := upsilonUpperBlock_step b17 h242
    have b19 : upsilonUpperBlock 100000000 224 19 = 1185947836 := upsilonUpperBlock_step b18 h243
    have b20 : upsilonUpperBlock 100000000 224 20 = 1185947836 := upsilonUpperBlock_step b19 h244
    have b21 : upsilonUpperBlock 100000000 224 21 = 1185947836 := upsilonUpperBlock_step b20 h245
    have b22 : upsilonUpperBlock 100000000 224 22 = 1185947836 := upsilonUpperBlock_step b21 h246
    have b23 : upsilonUpperBlock 100000000 224 23 = 1315577466 := upsilonUpperBlock_step b22 h247
    have b24 : upsilonUpperBlock 100000000 224 24 = 1315577466 := upsilonUpperBlock_step b23 h248
    have b25 : upsilonUpperBlock 100000000 224 25 = 1520455515 := upsilonUpperBlock_step b24 h249
    have b26 : upsilonUpperBlock 100000000 224 26 = 1520455515 := upsilonUpperBlock_step b25 h250
    have b27 : upsilonUpperBlock 100000000 224 27 = 1621255516 := upsilonUpperBlock_step b26 h251
    have b28 : upsilonUpperBlock 100000000 224 28 = 1621255516 := upsilonUpperBlock_step b27 h252
    have b29 : upsilonUpperBlock 100000000 224 29 = 1752164607 := upsilonUpperBlock_step b28 h253
    have b30 : upsilonUpperBlock 100000000 224 30 = 1752164607 := upsilonUpperBlock_step b29 h254
    have b31 : upsilonUpperBlock 100000000 224 31 = 2089664608 := upsilonUpperBlock_step b30 h255
    have b32 : upsilonUpperBlock 100000000 224 32 = 2089664608 := upsilonUpperBlock_step b31 h256
    exact b32
  ·
    have h257 : upsilonUpperTerm 100000000 257 = 100781251 := by
      rw [upsilonUpperTerm_of_factors _ _ [257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h258 : upsilonUpperTerm 100000000 258 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h259 : upsilonUpperTerm 100000000 259 = 140740741 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h260 : upsilonUpperTerm 100000000 260 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h261 : upsilonUpperTerm 100000000 261 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h262 : upsilonUpperTerm 100000000 262 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h263 : upsilonUpperTerm 100000000 263 = 100763359 := by
      rw [upsilonUpperTerm_of_factors _ _ [263] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h264 : upsilonUpperTerm 100000000 264 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h265 : upsilonUpperTerm 100000000 265 = 155769231 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h266 : upsilonUpperTerm 100000000 266 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h267 : upsilonUpperTerm 100000000 267 = 204545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h268 : upsilonUpperTerm 100000000 268 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h269 : upsilonUpperTerm 100000000 269 = 100746269 := by
      rw [upsilonUpperTerm_of_factors _ _ [269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h270 : upsilonUpperTerm 100000000 270 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h271 : upsilonUpperTerm 100000000 271 = 100740741 := by
      rw [upsilonUpperTerm_of_factors _ _ [271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h272 : upsilonUpperTerm 100000000 272 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h273 : upsilonUpperTerm 100000000 273 = 311111112 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h274 : upsilonUpperTerm 100000000 274 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h275 : upsilonUpperTerm 100000000 275 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h276 : upsilonUpperTerm 100000000 276 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h277 : upsilonUpperTerm 100000000 277 = 100724638 := by
      rw [upsilonUpperTerm_of_factors _ _ [277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h278 : upsilonUpperTerm 100000000 278 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h279 : upsilonUpperTerm 100000000 279 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h280 : upsilonUpperTerm 100000000 280 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h281 : upsilonUpperTerm 100000000 281 = 100714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h282 : upsilonUpperTerm 100000000 282 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 256 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 256 1 = 100781251 := upsilonUpperBlock_step b0 h257
    have b2 : upsilonUpperBlock 100000000 256 2 = 100781251 := upsilonUpperBlock_step b1 h258
    have b3 : upsilonUpperBlock 100000000 256 3 = 241521992 := upsilonUpperBlock_step b2 h259
    have b4 : upsilonUpperBlock 100000000 256 4 = 241521992 := upsilonUpperBlock_step b3 h260
    have b5 : upsilonUpperBlock 100000000 256 5 = 241521992 := upsilonUpperBlock_step b4 h261
    have b6 : upsilonUpperBlock 100000000 256 6 = 241521992 := upsilonUpperBlock_step b5 h262
    have b7 : upsilonUpperBlock 100000000 256 7 = 342285351 := upsilonUpperBlock_step b6 h263
    have b8 : upsilonUpperBlock 100000000 256 8 = 342285351 := upsilonUpperBlock_step b7 h264
    have b9 : upsilonUpperBlock 100000000 256 9 = 498054582 := upsilonUpperBlock_step b8 h265
    have b10 : upsilonUpperBlock 100000000 256 10 = 498054582 := upsilonUpperBlock_step b9 h266
    have b11 : upsilonUpperBlock 100000000 256 11 = 702600037 := upsilonUpperBlock_step b10 h267
    have b12 : upsilonUpperBlock 100000000 256 12 = 702600037 := upsilonUpperBlock_step b11 h268
    have b13 : upsilonUpperBlock 100000000 256 13 = 803346306 := upsilonUpperBlock_step b12 h269
    have b14 : upsilonUpperBlock 100000000 256 14 = 803346306 := upsilonUpperBlock_step b13 h270
    have b15 : upsilonUpperBlock 100000000 256 15 = 904087047 := upsilonUpperBlock_step b14 h271
    have b16 : upsilonUpperBlock 100000000 256 16 = 904087047 := upsilonUpperBlock_step b15 h272
    have b17 : upsilonUpperBlock 100000000 256 17 = 1215198159 := upsilonUpperBlock_step b16 h273
    have b18 : upsilonUpperBlock 100000000 256 18 = 1215198159 := upsilonUpperBlock_step b17 h274
    have b19 : upsilonUpperBlock 100000000 256 19 = 1215198159 := upsilonUpperBlock_step b18 h275
    have b20 : upsilonUpperBlock 100000000 256 20 = 1215198159 := upsilonUpperBlock_step b19 h276
    have b21 : upsilonUpperBlock 100000000 256 21 = 1315922797 := upsilonUpperBlock_step b20 h277
    have b22 : upsilonUpperBlock 100000000 256 22 = 1315922797 := upsilonUpperBlock_step b21 h278
    have b23 : upsilonUpperBlock 100000000 256 23 = 1315922797 := upsilonUpperBlock_step b22 h279
    have b24 : upsilonUpperBlock 100000000 256 24 = 1315922797 := upsilonUpperBlock_step b23 h280
    have b25 : upsilonUpperBlock 100000000 256 25 = 1416637083 := upsilonUpperBlock_step b24 h281
    have b26 : upsilonUpperBlock 100000000 256 26 = 1416637083 := upsilonUpperBlock_step b25 h282
    exact b26

end Subcubic.UpsilonFinite
