import Subcubic.Wheel210FinitePart20

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_21 :
    wheelScaledBlock 100000000 3137 63 = 420535 ∧
    wheelScaledBlock 100000000 3200 64 = 443028 ∧
    wheelScaledBlock 100000000 3264 64 = 409513 ∧
    wheelScaledBlock 100000000 3328 64 = 488369 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h3138 : wheelScaledTerm 100000000 3138 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3139 : wheelScaledTerm 100000000 3139 = 33068 := by
      rw [wheelScaledTerm_of_factors _ _ [43,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3140 : wheelScaledTerm 100000000 3140 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3141 : wheelScaledTerm 100000000 3141 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3142 : wheelScaledTerm 100000000 3142 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3143 : wheelScaledTerm 100000000 3143 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3144 : wheelScaledTerm 100000000 3144 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3145 : wheelScaledTerm 100000000 3145 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3146 : wheelScaledTerm 100000000 3146 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3147 : wheelScaledTerm 100000000 3147 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3148 : wheelScaledTerm 100000000 3148 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3149 : wheelScaledTerm 100000000 3149 = 32938 := by
      rw [wheelScaledTerm_of_factors _ _ [47,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3150 : wheelScaledTerm 100000000 3150 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3151 : wheelScaledTerm 100000000 3151 = 33422 := by
      rw [wheelScaledTerm_of_factors _ _ [23,137] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3152 : wheelScaledTerm 100000000 3152 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3153 : wheelScaledTerm 100000000 3153 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3154 : wheelScaledTerm 100000000 3154 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3155 : wheelScaledTerm 100000000 3155 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3156 : wheelScaledTerm 100000000 3156 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3157 : wheelScaledTerm 100000000 3157 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3158 : wheelScaledTerm 100000000 3158 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3159 : wheelScaledTerm 100000000 3159 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3160 : wheelScaledTerm 100000000 3160 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3161 : wheelScaledTerm 100000000 3161 = 33068 := by
      rw [wheelScaledTerm_of_factors _ _ [29,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3162 : wheelScaledTerm 100000000 3162 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3163 : wheelScaledTerm 100000000 3163 = 31625 := by
      rw [wheelScaledTerm_of_factors _ _ [3163] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3164 : wheelScaledTerm 100000000 3164 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3165 : wheelScaledTerm 100000000 3165 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3166 : wheelScaledTerm 100000000 3166 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3167 : wheelScaledTerm 100000000 3167 = 31585 := by
      rw [wheelScaledTerm_of_factors _ _ [3167] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3168 : wheelScaledTerm 100000000 3168 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3169 : wheelScaledTerm 100000000 3169 = 31565 := by
      rw [wheelScaledTerm_of_factors _ _ [3169] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3170 : wheelScaledTerm 100000000 3170 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3171 : wheelScaledTerm 100000000 3171 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3172 : wheelScaledTerm 100000000 3172 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3173 : wheelScaledTerm 100000000 3173 = 33467 := by
      rw [wheelScaledTerm_of_factors _ _ [19,167] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3174 : wheelScaledTerm 100000000 3174 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3175 : wheelScaledTerm 100000000 3175 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3176 : wheelScaledTerm 100000000 3176 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3177 : wheelScaledTerm 100000000 3177 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3178 : wheelScaledTerm 100000000 3178 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3179 : wheelScaledTerm 100000000 3179 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,17,17] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3180 : wheelScaledTerm 100000000 3180 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3181 : wheelScaledTerm 100000000 3181 = 31446 := by
      rw [wheelScaledTerm_of_factors _ _ [3181] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3182 : wheelScaledTerm 100000000 3182 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3183 : wheelScaledTerm 100000000 3183 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3184 : wheelScaledTerm 100000000 3184 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3185 : wheelScaledTerm 100000000 3185 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3186 : wheelScaledTerm 100000000 3186 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3187 : wheelScaledTerm 100000000 3187 = 31387 := by
      rw [wheelScaledTerm_of_factors _ _ [3187] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3188 : wheelScaledTerm 100000000 3188 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3189 : wheelScaledTerm 100000000 3189 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3190 : wheelScaledTerm 100000000 3190 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3191 : wheelScaledTerm 100000000 3191 = 31347 := by
      rw [wheelScaledTerm_of_factors _ _ [3191] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3192 : wheelScaledTerm 100000000 3192 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3193 : wheelScaledTerm 100000000 3193 = 32679 := by
      rw [wheelScaledTerm_of_factors _ _ [31,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3194 : wheelScaledTerm 100000000 3194 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3195 : wheelScaledTerm 100000000 3195 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3196 : wheelScaledTerm 100000000 3196 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3197 : wheelScaledTerm 100000000 3197 = 32938 := by
      rw [wheelScaledTerm_of_factors _ _ [23,139] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3198 : wheelScaledTerm 100000000 3198 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3199 : wheelScaledTerm 100000000 3199 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3200 : wheelScaledTerm 100000000 3200 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3137 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3137 1 = 0 := wheelScaledBlock_step b0 h3138
    have b2 : wheelScaledBlock 100000000 3137 2 = 33068 := wheelScaledBlock_step b1 h3139
    have b3 : wheelScaledBlock 100000000 3137 3 = 33068 := wheelScaledBlock_step b2 h3140
    have b4 : wheelScaledBlock 100000000 3137 4 = 33068 := wheelScaledBlock_step b3 h3141
    have b5 : wheelScaledBlock 100000000 3137 5 = 33068 := wheelScaledBlock_step b4 h3142
    have b6 : wheelScaledBlock 100000000 3137 6 = 33068 := wheelScaledBlock_step b5 h3143
    have b7 : wheelScaledBlock 100000000 3137 7 = 33068 := wheelScaledBlock_step b6 h3144
    have b8 : wheelScaledBlock 100000000 3137 8 = 33068 := wheelScaledBlock_step b7 h3145
    have b9 : wheelScaledBlock 100000000 3137 9 = 33068 := wheelScaledBlock_step b8 h3146
    have b10 : wheelScaledBlock 100000000 3137 10 = 33068 := wheelScaledBlock_step b9 h3147
    have b11 : wheelScaledBlock 100000000 3137 11 = 33068 := wheelScaledBlock_step b10 h3148
    have b12 : wheelScaledBlock 100000000 3137 12 = 66006 := wheelScaledBlock_step b11 h3149
    have b13 : wheelScaledBlock 100000000 3137 13 = 66006 := wheelScaledBlock_step b12 h3150
    have b14 : wheelScaledBlock 100000000 3137 14 = 99428 := wheelScaledBlock_step b13 h3151
    have b15 : wheelScaledBlock 100000000 3137 15 = 99428 := wheelScaledBlock_step b14 h3152
    have b16 : wheelScaledBlock 100000000 3137 16 = 99428 := wheelScaledBlock_step b15 h3153
    have b17 : wheelScaledBlock 100000000 3137 17 = 99428 := wheelScaledBlock_step b16 h3154
    have b18 : wheelScaledBlock 100000000 3137 18 = 99428 := wheelScaledBlock_step b17 h3155
    have b19 : wheelScaledBlock 100000000 3137 19 = 99428 := wheelScaledBlock_step b18 h3156
    have b20 : wheelScaledBlock 100000000 3137 20 = 99428 := wheelScaledBlock_step b19 h3157
    have b21 : wheelScaledBlock 100000000 3137 21 = 99428 := wheelScaledBlock_step b20 h3158
    have b22 : wheelScaledBlock 100000000 3137 22 = 99428 := wheelScaledBlock_step b21 h3159
    have b23 : wheelScaledBlock 100000000 3137 23 = 99428 := wheelScaledBlock_step b22 h3160
    have b24 : wheelScaledBlock 100000000 3137 24 = 132496 := wheelScaledBlock_step b23 h3161
    have b25 : wheelScaledBlock 100000000 3137 25 = 132496 := wheelScaledBlock_step b24 h3162
    have b26 : wheelScaledBlock 100000000 3137 26 = 164121 := wheelScaledBlock_step b25 h3163
    have b27 : wheelScaledBlock 100000000 3137 27 = 164121 := wheelScaledBlock_step b26 h3164
    have b28 : wheelScaledBlock 100000000 3137 28 = 164121 := wheelScaledBlock_step b27 h3165
    have b29 : wheelScaledBlock 100000000 3137 29 = 164121 := wheelScaledBlock_step b28 h3166
    have b30 : wheelScaledBlock 100000000 3137 30 = 195706 := wheelScaledBlock_step b29 h3167
    have b31 : wheelScaledBlock 100000000 3137 31 = 195706 := wheelScaledBlock_step b30 h3168
    have b32 : wheelScaledBlock 100000000 3137 32 = 227271 := wheelScaledBlock_step b31 h3169
    have b33 : wheelScaledBlock 100000000 3137 33 = 227271 := wheelScaledBlock_step b32 h3170
    have b34 : wheelScaledBlock 100000000 3137 34 = 227271 := wheelScaledBlock_step b33 h3171
    have b35 : wheelScaledBlock 100000000 3137 35 = 227271 := wheelScaledBlock_step b34 h3172
    have b36 : wheelScaledBlock 100000000 3137 36 = 260738 := wheelScaledBlock_step b35 h3173
    have b37 : wheelScaledBlock 100000000 3137 37 = 260738 := wheelScaledBlock_step b36 h3174
    have b38 : wheelScaledBlock 100000000 3137 38 = 260738 := wheelScaledBlock_step b37 h3175
    have b39 : wheelScaledBlock 100000000 3137 39 = 260738 := wheelScaledBlock_step b38 h3176
    have b40 : wheelScaledBlock 100000000 3137 40 = 260738 := wheelScaledBlock_step b39 h3177
    have b41 : wheelScaledBlock 100000000 3137 41 = 260738 := wheelScaledBlock_step b40 h3178
    have b42 : wheelScaledBlock 100000000 3137 42 = 260738 := wheelScaledBlock_step b41 h3179
    have b43 : wheelScaledBlock 100000000 3137 43 = 260738 := wheelScaledBlock_step b42 h3180
    have b44 : wheelScaledBlock 100000000 3137 44 = 292184 := wheelScaledBlock_step b43 h3181
    have b45 : wheelScaledBlock 100000000 3137 45 = 292184 := wheelScaledBlock_step b44 h3182
    have b46 : wheelScaledBlock 100000000 3137 46 = 292184 := wheelScaledBlock_step b45 h3183
    have b47 : wheelScaledBlock 100000000 3137 47 = 292184 := wheelScaledBlock_step b46 h3184
    have b48 : wheelScaledBlock 100000000 3137 48 = 292184 := wheelScaledBlock_step b47 h3185
    have b49 : wheelScaledBlock 100000000 3137 49 = 292184 := wheelScaledBlock_step b48 h3186
    have b50 : wheelScaledBlock 100000000 3137 50 = 323571 := wheelScaledBlock_step b49 h3187
    have b51 : wheelScaledBlock 100000000 3137 51 = 323571 := wheelScaledBlock_step b50 h3188
    have b52 : wheelScaledBlock 100000000 3137 52 = 323571 := wheelScaledBlock_step b51 h3189
    have b53 : wheelScaledBlock 100000000 3137 53 = 323571 := wheelScaledBlock_step b52 h3190
    have b54 : wheelScaledBlock 100000000 3137 54 = 354918 := wheelScaledBlock_step b53 h3191
    have b55 : wheelScaledBlock 100000000 3137 55 = 354918 := wheelScaledBlock_step b54 h3192
    have b56 : wheelScaledBlock 100000000 3137 56 = 387597 := wheelScaledBlock_step b55 h3193
    have b57 : wheelScaledBlock 100000000 3137 57 = 387597 := wheelScaledBlock_step b56 h3194
    have b58 : wheelScaledBlock 100000000 3137 58 = 387597 := wheelScaledBlock_step b57 h3195
    have b59 : wheelScaledBlock 100000000 3137 59 = 387597 := wheelScaledBlock_step b58 h3196
    have b60 : wheelScaledBlock 100000000 3137 60 = 420535 := wheelScaledBlock_step b59 h3197
    have b61 : wheelScaledBlock 100000000 3137 61 = 420535 := wheelScaledBlock_step b60 h3198
    have b62 : wheelScaledBlock 100000000 3137 62 = 420535 := wheelScaledBlock_step b61 h3199
    have b63 : wheelScaledBlock 100000000 3137 63 = 420535 := wheelScaledBlock_step b62 h3200
    exact b63
  ·
    have h3201 : wheelScaledTerm 100000000 3201 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3202 : wheelScaledTerm 100000000 3202 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3203 : wheelScaledTerm 100000000 3203 = 31230 := by
      rw [wheelScaledTerm_of_factors _ _ [3203] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3204 : wheelScaledTerm 100000000 3204 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3205 : wheelScaledTerm 100000000 3205 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3206 : wheelScaledTerm 100000000 3206 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3207 : wheelScaledTerm 100000000 3207 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3208 : wheelScaledTerm 100000000 3208 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3209 : wheelScaledTerm 100000000 3209 = 31172 := by
      rw [wheelScaledTerm_of_factors _ _ [3209] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3210 : wheelScaledTerm 100000000 3210 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3211 : wheelScaledTerm 100000000 3211 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [13,13,19] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3212 : wheelScaledTerm 100000000 3212 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3213 : wheelScaledTerm 100000000 3213 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3214 : wheelScaledTerm 100000000 3214 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3215 : wheelScaledTerm 100000000 3215 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3216 : wheelScaledTerm 100000000 3216 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3217 : wheelScaledTerm 100000000 3217 = 31094 := by
      rw [wheelScaledTerm_of_factors _ _ [3217] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3218 : wheelScaledTerm 100000000 3218 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3219 : wheelScaledTerm 100000000 3219 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3220 : wheelScaledTerm 100000000 3220 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3221 : wheelScaledTerm 100000000 3221 = 31055 := by
      rw [wheelScaledTerm_of_factors _ _ [3221] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3222 : wheelScaledTerm 100000000 3222 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3223 : wheelScaledTerm 100000000 3223 = 34246 := by
      rw [wheelScaledTerm_of_factors _ _ [11,293] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3224 : wheelScaledTerm 100000000 3224 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3225 : wheelScaledTerm 100000000 3225 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3226 : wheelScaledTerm 100000000 3226 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3227 : wheelScaledTerm 100000000 3227 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3228 : wheelScaledTerm 100000000 3228 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3229 : wheelScaledTerm 100000000 3229 = 30978 := by
      rw [wheelScaledTerm_of_factors _ _ [3229] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3230 : wheelScaledTerm 100000000 3230 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3231 : wheelScaledTerm 100000000 3231 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3232 : wheelScaledTerm 100000000 3232 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3233 : wheelScaledTerm 100000000 3233 = 32051 := by
      rw [wheelScaledTerm_of_factors _ _ [53,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3234 : wheelScaledTerm 100000000 3234 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3235 : wheelScaledTerm 100000000 3235 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3236 : wheelScaledTerm 100000000 3236 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3237 : wheelScaledTerm 100000000 3237 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3238 : wheelScaledTerm 100000000 3238 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3239 : wheelScaledTerm 100000000 3239 = 32051 := by
      rw [wheelScaledTerm_of_factors _ _ [41,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3240 : wheelScaledTerm 100000000 3240 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3241 : wheelScaledTerm 100000000 3241 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3242 : wheelScaledTerm 100000000 3242 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3243 : wheelScaledTerm 100000000 3243 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3244 : wheelScaledTerm 100000000 3244 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3245 : wheelScaledTerm 100000000 3245 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3246 : wheelScaledTerm 100000000 3246 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3247 : wheelScaledTerm 100000000 3247 = 32894 := by
      rw [wheelScaledTerm_of_factors _ _ [17,191] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3248 : wheelScaledTerm 100000000 3248 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3249 : wheelScaledTerm 100000000 3249 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3250 : wheelScaledTerm 100000000 3250 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3251 : wheelScaledTerm 100000000 3251 = 30769 := by
      rw [wheelScaledTerm_of_factors _ _ [3251] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3252 : wheelScaledTerm 100000000 3252 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3253 : wheelScaledTerm 100000000 3253 = 30750 := by
      rw [wheelScaledTerm_of_factors _ _ [3253] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3254 : wheelScaledTerm 100000000 3254 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3255 : wheelScaledTerm 100000000 3255 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3256 : wheelScaledTerm 100000000 3256 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3257 : wheelScaledTerm 100000000 3257 = 30712 := by
      rw [wheelScaledTerm_of_factors _ _ [3257] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3258 : wheelScaledTerm 100000000 3258 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3259 : wheelScaledTerm 100000000 3259 = 30693 := by
      rw [wheelScaledTerm_of_factors _ _ [3259] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3260 : wheelScaledTerm 100000000 3260 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3261 : wheelScaledTerm 100000000 3261 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3262 : wheelScaledTerm 100000000 3262 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3263 : wheelScaledTerm 100000000 3263 = 33333 := by
      rw [wheelScaledTerm_of_factors _ _ [13,251] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3264 : wheelScaledTerm 100000000 3264 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3200 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3200 1 = 0 := wheelScaledBlock_step b0 h3201
    have b2 : wheelScaledBlock 100000000 3200 2 = 0 := wheelScaledBlock_step b1 h3202
    have b3 : wheelScaledBlock 100000000 3200 3 = 31230 := wheelScaledBlock_step b2 h3203
    have b4 : wheelScaledBlock 100000000 3200 4 = 31230 := wheelScaledBlock_step b3 h3204
    have b5 : wheelScaledBlock 100000000 3200 5 = 31230 := wheelScaledBlock_step b4 h3205
    have b6 : wheelScaledBlock 100000000 3200 6 = 31230 := wheelScaledBlock_step b5 h3206
    have b7 : wheelScaledBlock 100000000 3200 7 = 31230 := wheelScaledBlock_step b6 h3207
    have b8 : wheelScaledBlock 100000000 3200 8 = 31230 := wheelScaledBlock_step b7 h3208
    have b9 : wheelScaledBlock 100000000 3200 9 = 62402 := wheelScaledBlock_step b8 h3209
    have b10 : wheelScaledBlock 100000000 3200 10 = 62402 := wheelScaledBlock_step b9 h3210
    have b11 : wheelScaledBlock 100000000 3200 11 = 62402 := wheelScaledBlock_step b10 h3211
    have b12 : wheelScaledBlock 100000000 3200 12 = 62402 := wheelScaledBlock_step b11 h3212
    have b13 : wheelScaledBlock 100000000 3200 13 = 62402 := wheelScaledBlock_step b12 h3213
    have b14 : wheelScaledBlock 100000000 3200 14 = 62402 := wheelScaledBlock_step b13 h3214
    have b15 : wheelScaledBlock 100000000 3200 15 = 62402 := wheelScaledBlock_step b14 h3215
    have b16 : wheelScaledBlock 100000000 3200 16 = 62402 := wheelScaledBlock_step b15 h3216
    have b17 : wheelScaledBlock 100000000 3200 17 = 93496 := wheelScaledBlock_step b16 h3217
    have b18 : wheelScaledBlock 100000000 3200 18 = 93496 := wheelScaledBlock_step b17 h3218
    have b19 : wheelScaledBlock 100000000 3200 19 = 93496 := wheelScaledBlock_step b18 h3219
    have b20 : wheelScaledBlock 100000000 3200 20 = 93496 := wheelScaledBlock_step b19 h3220
    have b21 : wheelScaledBlock 100000000 3200 21 = 124551 := wheelScaledBlock_step b20 h3221
    have b22 : wheelScaledBlock 100000000 3200 22 = 124551 := wheelScaledBlock_step b21 h3222
    have b23 : wheelScaledBlock 100000000 3200 23 = 158797 := wheelScaledBlock_step b22 h3223
    have b24 : wheelScaledBlock 100000000 3200 24 = 158797 := wheelScaledBlock_step b23 h3224
    have b25 : wheelScaledBlock 100000000 3200 25 = 158797 := wheelScaledBlock_step b24 h3225
    have b26 : wheelScaledBlock 100000000 3200 26 = 158797 := wheelScaledBlock_step b25 h3226
    have b27 : wheelScaledBlock 100000000 3200 27 = 158797 := wheelScaledBlock_step b26 h3227
    have b28 : wheelScaledBlock 100000000 3200 28 = 158797 := wheelScaledBlock_step b27 h3228
    have b29 : wheelScaledBlock 100000000 3200 29 = 189775 := wheelScaledBlock_step b28 h3229
    have b30 : wheelScaledBlock 100000000 3200 30 = 189775 := wheelScaledBlock_step b29 h3230
    have b31 : wheelScaledBlock 100000000 3200 31 = 189775 := wheelScaledBlock_step b30 h3231
    have b32 : wheelScaledBlock 100000000 3200 32 = 189775 := wheelScaledBlock_step b31 h3232
    have b33 : wheelScaledBlock 100000000 3200 33 = 221826 := wheelScaledBlock_step b32 h3233
    have b34 : wheelScaledBlock 100000000 3200 34 = 221826 := wheelScaledBlock_step b33 h3234
    have b35 : wheelScaledBlock 100000000 3200 35 = 221826 := wheelScaledBlock_step b34 h3235
    have b36 : wheelScaledBlock 100000000 3200 36 = 221826 := wheelScaledBlock_step b35 h3236
    have b37 : wheelScaledBlock 100000000 3200 37 = 221826 := wheelScaledBlock_step b36 h3237
    have b38 : wheelScaledBlock 100000000 3200 38 = 221826 := wheelScaledBlock_step b37 h3238
    have b39 : wheelScaledBlock 100000000 3200 39 = 253877 := wheelScaledBlock_step b38 h3239
    have b40 : wheelScaledBlock 100000000 3200 40 = 253877 := wheelScaledBlock_step b39 h3240
    have b41 : wheelScaledBlock 100000000 3200 41 = 253877 := wheelScaledBlock_step b40 h3241
    have b42 : wheelScaledBlock 100000000 3200 42 = 253877 := wheelScaledBlock_step b41 h3242
    have b43 : wheelScaledBlock 100000000 3200 43 = 253877 := wheelScaledBlock_step b42 h3243
    have b44 : wheelScaledBlock 100000000 3200 44 = 253877 := wheelScaledBlock_step b43 h3244
    have b45 : wheelScaledBlock 100000000 3200 45 = 253877 := wheelScaledBlock_step b44 h3245
    have b46 : wheelScaledBlock 100000000 3200 46 = 253877 := wheelScaledBlock_step b45 h3246
    have b47 : wheelScaledBlock 100000000 3200 47 = 286771 := wheelScaledBlock_step b46 h3247
    have b48 : wheelScaledBlock 100000000 3200 48 = 286771 := wheelScaledBlock_step b47 h3248
    have b49 : wheelScaledBlock 100000000 3200 49 = 286771 := wheelScaledBlock_step b48 h3249
    have b50 : wheelScaledBlock 100000000 3200 50 = 286771 := wheelScaledBlock_step b49 h3250
    have b51 : wheelScaledBlock 100000000 3200 51 = 317540 := wheelScaledBlock_step b50 h3251
    have b52 : wheelScaledBlock 100000000 3200 52 = 317540 := wheelScaledBlock_step b51 h3252
    have b53 : wheelScaledBlock 100000000 3200 53 = 348290 := wheelScaledBlock_step b52 h3253
    have b54 : wheelScaledBlock 100000000 3200 54 = 348290 := wheelScaledBlock_step b53 h3254
    have b55 : wheelScaledBlock 100000000 3200 55 = 348290 := wheelScaledBlock_step b54 h3255
    have b56 : wheelScaledBlock 100000000 3200 56 = 348290 := wheelScaledBlock_step b55 h3256
    have b57 : wheelScaledBlock 100000000 3200 57 = 379002 := wheelScaledBlock_step b56 h3257
    have b58 : wheelScaledBlock 100000000 3200 58 = 379002 := wheelScaledBlock_step b57 h3258
    have b59 : wheelScaledBlock 100000000 3200 59 = 409695 := wheelScaledBlock_step b58 h3259
    have b60 : wheelScaledBlock 100000000 3200 60 = 409695 := wheelScaledBlock_step b59 h3260
    have b61 : wheelScaledBlock 100000000 3200 61 = 409695 := wheelScaledBlock_step b60 h3261
    have b62 : wheelScaledBlock 100000000 3200 62 = 409695 := wheelScaledBlock_step b61 h3262
    have b63 : wheelScaledBlock 100000000 3200 63 = 443028 := wheelScaledBlock_step b62 h3263
    have b64 : wheelScaledBlock 100000000 3200 64 = 443028 := wheelScaledBlock_step b63 h3264
    exact b64
  ·
    have h3265 : wheelScaledTerm 100000000 3265 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3266 : wheelScaledTerm 100000000 3266 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3267 : wheelScaledTerm 100000000 3267 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3268 : wheelScaledTerm 100000000 3268 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3269 : wheelScaledTerm 100000000 3269 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3270 : wheelScaledTerm 100000000 3270 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3271 : wheelScaledTerm 100000000 3271 = 30581 := by
      rw [wheelScaledTerm_of_factors _ _ [3271] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3272 : wheelScaledTerm 100000000 3272 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3273 : wheelScaledTerm 100000000 3273 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3274 : wheelScaledTerm 100000000 3274 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3275 : wheelScaledTerm 100000000 3275 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3276 : wheelScaledTerm 100000000 3276 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3277 : wheelScaledTerm 100000000 3277 = 31887 := by
      rw [wheelScaledTerm_of_factors _ _ [29,113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3278 : wheelScaledTerm 100000000 3278 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3279 : wheelScaledTerm 100000000 3279 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3280 : wheelScaledTerm 100000000 3280 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3281 : wheelScaledTerm 100000000 3281 = 32552 := by
      rw [wheelScaledTerm_of_factors _ _ [17,193] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3282 : wheelScaledTerm 100000000 3282 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3283 : wheelScaledTerm 100000000 3283 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3284 : wheelScaledTerm 100000000 3284 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3285 : wheelScaledTerm 100000000 3285 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3286 : wheelScaledTerm 100000000 3286 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3287 : wheelScaledTerm 100000000 3287 = 32299 := by
      rw [wheelScaledTerm_of_factors _ _ [19,173] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3288 : wheelScaledTerm 100000000 3288 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3289 : wheelScaledTerm 100000000 3289 = 37878 := by
      rw [wheelScaledTerm_of_factors _ _ [11,13,23] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3290 : wheelScaledTerm 100000000 3290 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3291 : wheelScaledTerm 100000000 3291 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3292 : wheelScaledTerm 100000000 3292 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3293 : wheelScaledTerm 100000000 3293 = 31565 := by
      rw [wheelScaledTerm_of_factors _ _ [37,89] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3294 : wheelScaledTerm 100000000 3294 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3295 : wheelScaledTerm 100000000 3295 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3296 : wheelScaledTerm 100000000 3296 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3297 : wheelScaledTerm 100000000 3297 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3298 : wheelScaledTerm 100000000 3298 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3299 : wheelScaledTerm 100000000 3299 = 30321 := by
      rw [wheelScaledTerm_of_factors _ _ [3299] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3300 : wheelScaledTerm 100000000 3300 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3301 : wheelScaledTerm 100000000 3301 = 30303 := by
      rw [wheelScaledTerm_of_factors _ _ [3301] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3302 : wheelScaledTerm 100000000 3302 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3303 : wheelScaledTerm 100000000 3303 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3304 : wheelScaledTerm 100000000 3304 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3305 : wheelScaledTerm 100000000 3305 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3306 : wheelScaledTerm 100000000 3306 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3307 : wheelScaledTerm 100000000 3307 = 30248 := by
      rw [wheelScaledTerm_of_factors _ _ [3307] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3308 : wheelScaledTerm 100000000 3308 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3309 : wheelScaledTerm 100000000 3309 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3310 : wheelScaledTerm 100000000 3310 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3311 : wheelScaledTerm 100000000 3311 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3312 : wheelScaledTerm 100000000 3312 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3313 : wheelScaledTerm 100000000 3313 = 30193 := by
      rw [wheelScaledTerm_of_factors _ _ [3313] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3314 : wheelScaledTerm 100000000 3314 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3315 : wheelScaledTerm 100000000 3315 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3316 : wheelScaledTerm 100000000 3316 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3317 : wheelScaledTerm 100000000 3317 = 31446 := by
      rw [wheelScaledTerm_of_factors _ _ [31,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3318 : wheelScaledTerm 100000000 3318 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3319 : wheelScaledTerm 100000000 3319 = 30138 := by
      rw [wheelScaledTerm_of_factors _ _ [3319] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3320 : wheelScaledTerm 100000000 3320 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3321 : wheelScaledTerm 100000000 3321 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3322 : wheelScaledTerm 100000000 3322 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3323 : wheelScaledTerm 100000000 3323 = 30102 := by
      rw [wheelScaledTerm_of_factors _ _ [3323] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3324 : wheelScaledTerm 100000000 3324 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3325 : wheelScaledTerm 100000000 3325 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3326 : wheelScaledTerm 100000000 3326 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3327 : wheelScaledTerm 100000000 3327 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3328 : wheelScaledTerm 100000000 3328 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3264 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3264 1 = 0 := wheelScaledBlock_step b0 h3265
    have b2 : wheelScaledBlock 100000000 3264 2 = 0 := wheelScaledBlock_step b1 h3266
    have b3 : wheelScaledBlock 100000000 3264 3 = 0 := wheelScaledBlock_step b2 h3267
    have b4 : wheelScaledBlock 100000000 3264 4 = 0 := wheelScaledBlock_step b3 h3268
    have b5 : wheelScaledBlock 100000000 3264 5 = 0 := wheelScaledBlock_step b4 h3269
    have b6 : wheelScaledBlock 100000000 3264 6 = 0 := wheelScaledBlock_step b5 h3270
    have b7 : wheelScaledBlock 100000000 3264 7 = 30581 := wheelScaledBlock_step b6 h3271
    have b8 : wheelScaledBlock 100000000 3264 8 = 30581 := wheelScaledBlock_step b7 h3272
    have b9 : wheelScaledBlock 100000000 3264 9 = 30581 := wheelScaledBlock_step b8 h3273
    have b10 : wheelScaledBlock 100000000 3264 10 = 30581 := wheelScaledBlock_step b9 h3274
    have b11 : wheelScaledBlock 100000000 3264 11 = 30581 := wheelScaledBlock_step b10 h3275
    have b12 : wheelScaledBlock 100000000 3264 12 = 30581 := wheelScaledBlock_step b11 h3276
    have b13 : wheelScaledBlock 100000000 3264 13 = 62468 := wheelScaledBlock_step b12 h3277
    have b14 : wheelScaledBlock 100000000 3264 14 = 62468 := wheelScaledBlock_step b13 h3278
    have b15 : wheelScaledBlock 100000000 3264 15 = 62468 := wheelScaledBlock_step b14 h3279
    have b16 : wheelScaledBlock 100000000 3264 16 = 62468 := wheelScaledBlock_step b15 h3280
    have b17 : wheelScaledBlock 100000000 3264 17 = 95020 := wheelScaledBlock_step b16 h3281
    have b18 : wheelScaledBlock 100000000 3264 18 = 95020 := wheelScaledBlock_step b17 h3282
    have b19 : wheelScaledBlock 100000000 3264 19 = 95020 := wheelScaledBlock_step b18 h3283
    have b20 : wheelScaledBlock 100000000 3264 20 = 95020 := wheelScaledBlock_step b19 h3284
    have b21 : wheelScaledBlock 100000000 3264 21 = 95020 := wheelScaledBlock_step b20 h3285
    have b22 : wheelScaledBlock 100000000 3264 22 = 95020 := wheelScaledBlock_step b21 h3286
    have b23 : wheelScaledBlock 100000000 3264 23 = 127319 := wheelScaledBlock_step b22 h3287
    have b24 : wheelScaledBlock 100000000 3264 24 = 127319 := wheelScaledBlock_step b23 h3288
    have b25 : wheelScaledBlock 100000000 3264 25 = 165197 := wheelScaledBlock_step b24 h3289
    have b26 : wheelScaledBlock 100000000 3264 26 = 165197 := wheelScaledBlock_step b25 h3290
    have b27 : wheelScaledBlock 100000000 3264 27 = 165197 := wheelScaledBlock_step b26 h3291
    have b28 : wheelScaledBlock 100000000 3264 28 = 165197 := wheelScaledBlock_step b27 h3292
    have b29 : wheelScaledBlock 100000000 3264 29 = 196762 := wheelScaledBlock_step b28 h3293
    have b30 : wheelScaledBlock 100000000 3264 30 = 196762 := wheelScaledBlock_step b29 h3294
    have b31 : wheelScaledBlock 100000000 3264 31 = 196762 := wheelScaledBlock_step b30 h3295
    have b32 : wheelScaledBlock 100000000 3264 32 = 196762 := wheelScaledBlock_step b31 h3296
    have b33 : wheelScaledBlock 100000000 3264 33 = 196762 := wheelScaledBlock_step b32 h3297
    have b34 : wheelScaledBlock 100000000 3264 34 = 196762 := wheelScaledBlock_step b33 h3298
    have b35 : wheelScaledBlock 100000000 3264 35 = 227083 := wheelScaledBlock_step b34 h3299
    have b36 : wheelScaledBlock 100000000 3264 36 = 227083 := wheelScaledBlock_step b35 h3300
    have b37 : wheelScaledBlock 100000000 3264 37 = 257386 := wheelScaledBlock_step b36 h3301
    have b38 : wheelScaledBlock 100000000 3264 38 = 257386 := wheelScaledBlock_step b37 h3302
    have b39 : wheelScaledBlock 100000000 3264 39 = 257386 := wheelScaledBlock_step b38 h3303
    have b40 : wheelScaledBlock 100000000 3264 40 = 257386 := wheelScaledBlock_step b39 h3304
    have b41 : wheelScaledBlock 100000000 3264 41 = 257386 := wheelScaledBlock_step b40 h3305
    have b42 : wheelScaledBlock 100000000 3264 42 = 257386 := wheelScaledBlock_step b41 h3306
    have b43 : wheelScaledBlock 100000000 3264 43 = 287634 := wheelScaledBlock_step b42 h3307
    have b44 : wheelScaledBlock 100000000 3264 44 = 287634 := wheelScaledBlock_step b43 h3308
    have b45 : wheelScaledBlock 100000000 3264 45 = 287634 := wheelScaledBlock_step b44 h3309
    have b46 : wheelScaledBlock 100000000 3264 46 = 287634 := wheelScaledBlock_step b45 h3310
    have b47 : wheelScaledBlock 100000000 3264 47 = 287634 := wheelScaledBlock_step b46 h3311
    have b48 : wheelScaledBlock 100000000 3264 48 = 287634 := wheelScaledBlock_step b47 h3312
    have b49 : wheelScaledBlock 100000000 3264 49 = 317827 := wheelScaledBlock_step b48 h3313
    have b50 : wheelScaledBlock 100000000 3264 50 = 317827 := wheelScaledBlock_step b49 h3314
    have b51 : wheelScaledBlock 100000000 3264 51 = 317827 := wheelScaledBlock_step b50 h3315
    have b52 : wheelScaledBlock 100000000 3264 52 = 317827 := wheelScaledBlock_step b51 h3316
    have b53 : wheelScaledBlock 100000000 3264 53 = 349273 := wheelScaledBlock_step b52 h3317
    have b54 : wheelScaledBlock 100000000 3264 54 = 349273 := wheelScaledBlock_step b53 h3318
    have b55 : wheelScaledBlock 100000000 3264 55 = 379411 := wheelScaledBlock_step b54 h3319
    have b56 : wheelScaledBlock 100000000 3264 56 = 379411 := wheelScaledBlock_step b55 h3320
    have b57 : wheelScaledBlock 100000000 3264 57 = 379411 := wheelScaledBlock_step b56 h3321
    have b58 : wheelScaledBlock 100000000 3264 58 = 379411 := wheelScaledBlock_step b57 h3322
    have b59 : wheelScaledBlock 100000000 3264 59 = 409513 := wheelScaledBlock_step b58 h3323
    have b60 : wheelScaledBlock 100000000 3264 60 = 409513 := wheelScaledBlock_step b59 h3324
    have b61 : wheelScaledBlock 100000000 3264 61 = 409513 := wheelScaledBlock_step b60 h3325
    have b62 : wheelScaledBlock 100000000 3264 62 = 409513 := wheelScaledBlock_step b61 h3326
    have b63 : wheelScaledBlock 100000000 3264 63 = 409513 := wheelScaledBlock_step b62 h3327
    have b64 : wheelScaledBlock 100000000 3264 64 = 409513 := wheelScaledBlock_step b63 h3328
    exact b64
  ·
    have h3329 : wheelScaledTerm 100000000 3329 = 30048 := by
      rw [wheelScaledTerm_of_factors _ _ [3329] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3330 : wheelScaledTerm 100000000 3330 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3331 : wheelScaledTerm 100000000 3331 = 30030 := by
      rw [wheelScaledTerm_of_factors _ _ [3331] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3332 : wheelScaledTerm 100000000 3332 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3333 : wheelScaledTerm 100000000 3333 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3334 : wheelScaledTerm 100000000 3334 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3335 : wheelScaledTerm 100000000 3335 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3336 : wheelScaledTerm 100000000 3336 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3337 : wheelScaledTerm 100000000 3337 = 31055 := by
      rw [wheelScaledTerm_of_factors _ _ [47,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3338 : wheelScaledTerm 100000000 3338 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3339 : wheelScaledTerm 100000000 3339 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3340 : wheelScaledTerm 100000000 3340 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3341 : wheelScaledTerm 100000000 3341 = 32552 := by
      rw [wheelScaledTerm_of_factors _ _ [13,257] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3342 : wheelScaledTerm 100000000 3342 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3343 : wheelScaledTerm 100000000 3343 = 29922 := by
      rw [wheelScaledTerm_of_factors _ _ [3343] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3344 : wheelScaledTerm 100000000 3344 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3345 : wheelScaledTerm 100000000 3345 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3346 : wheelScaledTerm 100000000 3346 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3347 : wheelScaledTerm 100000000 3347 = 29886 := by
      rw [wheelScaledTerm_of_factors _ _ [3347] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3348 : wheelScaledTerm 100000000 3348 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3349 : wheelScaledTerm 100000000 3349 = 31887 := by
      rw [wheelScaledTerm_of_factors _ _ [17,197] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3350 : wheelScaledTerm 100000000 3350 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3351 : wheelScaledTerm 100000000 3351 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3352 : wheelScaledTerm 100000000 3352 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3353 : wheelScaledTerm 100000000 3353 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3354 : wheelScaledTerm 100000000 3354 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3355 : wheelScaledTerm 100000000 3355 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3356 : wheelScaledTerm 100000000 3356 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3357 : wheelScaledTerm 100000000 3357 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3358 : wheelScaledTerm 100000000 3358 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3359 : wheelScaledTerm 100000000 3359 = 29779 := by
      rw [wheelScaledTerm_of_factors _ _ [3359] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3360 : wheelScaledTerm 100000000 3360 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3361 : wheelScaledTerm 100000000 3361 = 29761 := by
      rw [wheelScaledTerm_of_factors _ _ [3361] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3362 : wheelScaledTerm 100000000 3362 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3363 : wheelScaledTerm 100000000 3363 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3364 : wheelScaledTerm 100000000 3364 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3365 : wheelScaledTerm 100000000 3365 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3366 : wheelScaledTerm 100000000 3366 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3367 : wheelScaledTerm 100000000 3367 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3368 : wheelScaledTerm 100000000 3368 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3369 : wheelScaledTerm 100000000 3369 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3370 : wheelScaledTerm 100000000 3370 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3371 : wheelScaledTerm 100000000 3371 = 29673 := by
      rw [wheelScaledTerm_of_factors _ _ [3371] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3372 : wheelScaledTerm 100000000 3372 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3373 : wheelScaledTerm 100000000 3373 = 29655 := by
      rw [wheelScaledTerm_of_factors _ _ [3373] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3374 : wheelScaledTerm 100000000 3374 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3375 : wheelScaledTerm 100000000 3375 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3376 : wheelScaledTerm 100000000 3376 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3377 : wheelScaledTerm 100000000 3377 = 32679 := by
      rw [wheelScaledTerm_of_factors _ _ [11,307] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3378 : wheelScaledTerm 100000000 3378 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3379 : wheelScaledTerm 100000000 3379 = 30864 := by
      rw [wheelScaledTerm_of_factors _ _ [31,109] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3380 : wheelScaledTerm 100000000 3380 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3381 : wheelScaledTerm 100000000 3381 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3382 : wheelScaledTerm 100000000 3382 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3383 : wheelScaledTerm 100000000 3383 = 31565 := by
      rw [wheelScaledTerm_of_factors _ _ [17,199] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3384 : wheelScaledTerm 100000000 3384 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3385 : wheelScaledTerm 100000000 3385 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3386 : wheelScaledTerm 100000000 3386 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3387 : wheelScaledTerm 100000000 3387 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3388 : wheelScaledTerm 100000000 3388 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3389 : wheelScaledTerm 100000000 3389 = 29515 := by
      rw [wheelScaledTerm_of_factors _ _ [3389] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3390 : wheelScaledTerm 100000000 3390 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h3391 : wheelScaledTerm 100000000 3391 = 29498 := by
      rw [wheelScaledTerm_of_factors _ _ [3391] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h3392 : wheelScaledTerm 100000000 3392 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 3328 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 3328 1 = 30048 := wheelScaledBlock_step b0 h3329
    have b2 : wheelScaledBlock 100000000 3328 2 = 30048 := wheelScaledBlock_step b1 h3330
    have b3 : wheelScaledBlock 100000000 3328 3 = 60078 := wheelScaledBlock_step b2 h3331
    have b4 : wheelScaledBlock 100000000 3328 4 = 60078 := wheelScaledBlock_step b3 h3332
    have b5 : wheelScaledBlock 100000000 3328 5 = 60078 := wheelScaledBlock_step b4 h3333
    have b6 : wheelScaledBlock 100000000 3328 6 = 60078 := wheelScaledBlock_step b5 h3334
    have b7 : wheelScaledBlock 100000000 3328 7 = 60078 := wheelScaledBlock_step b6 h3335
    have b8 : wheelScaledBlock 100000000 3328 8 = 60078 := wheelScaledBlock_step b7 h3336
    have b9 : wheelScaledBlock 100000000 3328 9 = 91133 := wheelScaledBlock_step b8 h3337
    have b10 : wheelScaledBlock 100000000 3328 10 = 91133 := wheelScaledBlock_step b9 h3338
    have b11 : wheelScaledBlock 100000000 3328 11 = 91133 := wheelScaledBlock_step b10 h3339
    have b12 : wheelScaledBlock 100000000 3328 12 = 91133 := wheelScaledBlock_step b11 h3340
    have b13 : wheelScaledBlock 100000000 3328 13 = 123685 := wheelScaledBlock_step b12 h3341
    have b14 : wheelScaledBlock 100000000 3328 14 = 123685 := wheelScaledBlock_step b13 h3342
    have b15 : wheelScaledBlock 100000000 3328 15 = 153607 := wheelScaledBlock_step b14 h3343
    have b16 : wheelScaledBlock 100000000 3328 16 = 153607 := wheelScaledBlock_step b15 h3344
    have b17 : wheelScaledBlock 100000000 3328 17 = 153607 := wheelScaledBlock_step b16 h3345
    have b18 : wheelScaledBlock 100000000 3328 18 = 153607 := wheelScaledBlock_step b17 h3346
    have b19 : wheelScaledBlock 100000000 3328 19 = 183493 := wheelScaledBlock_step b18 h3347
    have b20 : wheelScaledBlock 100000000 3328 20 = 183493 := wheelScaledBlock_step b19 h3348
    have b21 : wheelScaledBlock 100000000 3328 21 = 215380 := wheelScaledBlock_step b20 h3349
    have b22 : wheelScaledBlock 100000000 3328 22 = 215380 := wheelScaledBlock_step b21 h3350
    have b23 : wheelScaledBlock 100000000 3328 23 = 215380 := wheelScaledBlock_step b22 h3351
    have b24 : wheelScaledBlock 100000000 3328 24 = 215380 := wheelScaledBlock_step b23 h3352
    have b25 : wheelScaledBlock 100000000 3328 25 = 215380 := wheelScaledBlock_step b24 h3353
    have b26 : wheelScaledBlock 100000000 3328 26 = 215380 := wheelScaledBlock_step b25 h3354
    have b27 : wheelScaledBlock 100000000 3328 27 = 215380 := wheelScaledBlock_step b26 h3355
    have b28 : wheelScaledBlock 100000000 3328 28 = 215380 := wheelScaledBlock_step b27 h3356
    have b29 : wheelScaledBlock 100000000 3328 29 = 215380 := wheelScaledBlock_step b28 h3357
    have b30 : wheelScaledBlock 100000000 3328 30 = 215380 := wheelScaledBlock_step b29 h3358
    have b31 : wheelScaledBlock 100000000 3328 31 = 245159 := wheelScaledBlock_step b30 h3359
    have b32 : wheelScaledBlock 100000000 3328 32 = 245159 := wheelScaledBlock_step b31 h3360
    have b33 : wheelScaledBlock 100000000 3328 33 = 274920 := wheelScaledBlock_step b32 h3361
    have b34 : wheelScaledBlock 100000000 3328 34 = 274920 := wheelScaledBlock_step b33 h3362
    have b35 : wheelScaledBlock 100000000 3328 35 = 274920 := wheelScaledBlock_step b34 h3363
    have b36 : wheelScaledBlock 100000000 3328 36 = 274920 := wheelScaledBlock_step b35 h3364
    have b37 : wheelScaledBlock 100000000 3328 37 = 274920 := wheelScaledBlock_step b36 h3365
    have b38 : wheelScaledBlock 100000000 3328 38 = 274920 := wheelScaledBlock_step b37 h3366
    have b39 : wheelScaledBlock 100000000 3328 39 = 274920 := wheelScaledBlock_step b38 h3367
    have b40 : wheelScaledBlock 100000000 3328 40 = 274920 := wheelScaledBlock_step b39 h3368
    have b41 : wheelScaledBlock 100000000 3328 41 = 274920 := wheelScaledBlock_step b40 h3369
    have b42 : wheelScaledBlock 100000000 3328 42 = 274920 := wheelScaledBlock_step b41 h3370
    have b43 : wheelScaledBlock 100000000 3328 43 = 304593 := wheelScaledBlock_step b42 h3371
    have b44 : wheelScaledBlock 100000000 3328 44 = 304593 := wheelScaledBlock_step b43 h3372
    have b45 : wheelScaledBlock 100000000 3328 45 = 334248 := wheelScaledBlock_step b44 h3373
    have b46 : wheelScaledBlock 100000000 3328 46 = 334248 := wheelScaledBlock_step b45 h3374
    have b47 : wheelScaledBlock 100000000 3328 47 = 334248 := wheelScaledBlock_step b46 h3375
    have b48 : wheelScaledBlock 100000000 3328 48 = 334248 := wheelScaledBlock_step b47 h3376
    have b49 : wheelScaledBlock 100000000 3328 49 = 366927 := wheelScaledBlock_step b48 h3377
    have b50 : wheelScaledBlock 100000000 3328 50 = 366927 := wheelScaledBlock_step b49 h3378
    have b51 : wheelScaledBlock 100000000 3328 51 = 397791 := wheelScaledBlock_step b50 h3379
    have b52 : wheelScaledBlock 100000000 3328 52 = 397791 := wheelScaledBlock_step b51 h3380
    have b53 : wheelScaledBlock 100000000 3328 53 = 397791 := wheelScaledBlock_step b52 h3381
    have b54 : wheelScaledBlock 100000000 3328 54 = 397791 := wheelScaledBlock_step b53 h3382
    have b55 : wheelScaledBlock 100000000 3328 55 = 429356 := wheelScaledBlock_step b54 h3383
    have b56 : wheelScaledBlock 100000000 3328 56 = 429356 := wheelScaledBlock_step b55 h3384
    have b57 : wheelScaledBlock 100000000 3328 57 = 429356 := wheelScaledBlock_step b56 h3385
    have b58 : wheelScaledBlock 100000000 3328 58 = 429356 := wheelScaledBlock_step b57 h3386
    have b59 : wheelScaledBlock 100000000 3328 59 = 429356 := wheelScaledBlock_step b58 h3387
    have b60 : wheelScaledBlock 100000000 3328 60 = 429356 := wheelScaledBlock_step b59 h3388
    have b61 : wheelScaledBlock 100000000 3328 61 = 458871 := wheelScaledBlock_step b60 h3389
    have b62 : wheelScaledBlock 100000000 3328 62 = 458871 := wheelScaledBlock_step b61 h3390
    have b63 : wheelScaledBlock 100000000 3328 63 = 488369 := wheelScaledBlock_step b62 h3391
    have b64 : wheelScaledBlock 100000000 3328 64 = 488369 := wheelScaledBlock_step b63 h3392
    exact b64

end Subcubic.Wheel210.Finite
