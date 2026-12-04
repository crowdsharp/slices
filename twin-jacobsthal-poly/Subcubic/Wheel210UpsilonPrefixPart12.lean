import Subcubic.Wheel210UpsilonPrefixPart10

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.Wheel210.UpsilonFinite

theorem block_table_12 :
    wheelUpsilonUpperBlock 100000000 2080 32 = 721837154 ∧
    wheelUpsilonUpperBlock 100000000 2112 6 = 210213745 ∧
    wheelUpsilonUpperBlock 100000000 2118 26 = 739825341 ∧
    wheelUpsilonUpperBlock 100000000 2144 32 = 775901726 ∧
    wheelUpsilonUpperBlock 100000000 2176 32 = 640395128 ∧
    wheelUpsilonUpperBlock 100000000 2208 32 = 625953726 ∧
    wheelUpsilonUpperBlock 100000000 2240 32 = 737081503 ∧
    wheelUpsilonUpperBlock 100000000 2272 32 = 719118928 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2081 : wheelUpsilonUpperTerm 100000000 2081 = 100096154 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2081] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2082 : wheelUpsilonUpperTerm 100000000 2082 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2083 : wheelUpsilonUpperTerm 100000000 2083 = 100096062 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2083] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2084 : wheelUpsilonUpperTerm 100000000 2084 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2085 : wheelUpsilonUpperTerm 100000000 2085 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2086 : wheelUpsilonUpperTerm 100000000 2086 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2087 : wheelUpsilonUpperTerm 100000000 2087 = 100095878 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2088 : wheelUpsilonUpperTerm 100000000 2088 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2089 : wheelUpsilonUpperTerm 100000000 2089 = 100095786 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2089] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2090 : wheelUpsilonUpperTerm 100000000 2090 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2091 : wheelUpsilonUpperTerm 100000000 2091 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2092 : wheelUpsilonUpperTerm 100000000 2092 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2093 : wheelUpsilonUpperTerm 100000000 2093 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2094 : wheelUpsilonUpperTerm 100000000 2094 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2095 : wheelUpsilonUpperTerm 100000000 2095 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2096 : wheelUpsilonUpperTerm 100000000 2096 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2097 : wheelUpsilonUpperTerm 100000000 2097 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2098 : wheelUpsilonUpperTerm 100000000 2098 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2099 : wheelUpsilonUpperTerm 100000000 2099 = 100095329 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2099] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2100 : wheelUpsilonUpperTerm 100000000 2100 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2101 : wheelUpsilonUpperTerm 100000000 2101 = 121263158 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2102 : wheelUpsilonUpperTerm 100000000 2102 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2103 : wheelUpsilonUpperTerm 100000000 2103 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2104 : wheelUpsilonUpperTerm 100000000 2104 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2105 : wheelUpsilonUpperTerm 100000000 2105 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2106 : wheelUpsilonUpperTerm 100000000 2106 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2107 : wheelUpsilonUpperTerm 100000000 2107 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2108 : wheelUpsilonUpperTerm 100000000 2108 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2109 : wheelUpsilonUpperTerm 100000000 2109 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2110 : wheelUpsilonUpperTerm 100000000 2110 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2111 : wheelUpsilonUpperTerm 100000000 2111 = 100094787 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2111] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2112 : wheelUpsilonUpperTerm 100000000 2112 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2080 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2080 1 = 100096154 := wheelUpsilonUpperBlock_step b0 h2081
    have b2 : wheelUpsilonUpperBlock 100000000 2080 2 = 100096154 := wheelUpsilonUpperBlock_step b1 h2082
    have b3 : wheelUpsilonUpperBlock 100000000 2080 3 = 200192216 := wheelUpsilonUpperBlock_step b2 h2083
    have b4 : wheelUpsilonUpperBlock 100000000 2080 4 = 200192216 := wheelUpsilonUpperBlock_step b3 h2084
    have b5 : wheelUpsilonUpperBlock 100000000 2080 5 = 200192216 := wheelUpsilonUpperBlock_step b4 h2085
    have b6 : wheelUpsilonUpperBlock 100000000 2080 6 = 200192216 := wheelUpsilonUpperBlock_step b5 h2086
    have b7 : wheelUpsilonUpperBlock 100000000 2080 7 = 300288094 := wheelUpsilonUpperBlock_step b6 h2087
    have b8 : wheelUpsilonUpperBlock 100000000 2080 8 = 300288094 := wheelUpsilonUpperBlock_step b7 h2088
    have b9 : wheelUpsilonUpperBlock 100000000 2080 9 = 400383880 := wheelUpsilonUpperBlock_step b8 h2089
    have b10 : wheelUpsilonUpperBlock 100000000 2080 10 = 400383880 := wheelUpsilonUpperBlock_step b9 h2090
    have b11 : wheelUpsilonUpperBlock 100000000 2080 11 = 400383880 := wheelUpsilonUpperBlock_step b10 h2091
    have b12 : wheelUpsilonUpperBlock 100000000 2080 12 = 400383880 := wheelUpsilonUpperBlock_step b11 h2092
    have b13 : wheelUpsilonUpperBlock 100000000 2080 13 = 400383880 := wheelUpsilonUpperBlock_step b12 h2093
    have b14 : wheelUpsilonUpperBlock 100000000 2080 14 = 400383880 := wheelUpsilonUpperBlock_step b13 h2094
    have b15 : wheelUpsilonUpperBlock 100000000 2080 15 = 400383880 := wheelUpsilonUpperBlock_step b14 h2095
    have b16 : wheelUpsilonUpperBlock 100000000 2080 16 = 400383880 := wheelUpsilonUpperBlock_step b15 h2096
    have b17 : wheelUpsilonUpperBlock 100000000 2080 17 = 400383880 := wheelUpsilonUpperBlock_step b16 h2097
    have b18 : wheelUpsilonUpperBlock 100000000 2080 18 = 400383880 := wheelUpsilonUpperBlock_step b17 h2098
    have b19 : wheelUpsilonUpperBlock 100000000 2080 19 = 500479209 := wheelUpsilonUpperBlock_step b18 h2099
    have b20 : wheelUpsilonUpperBlock 100000000 2080 20 = 500479209 := wheelUpsilonUpperBlock_step b19 h2100
    have b21 : wheelUpsilonUpperBlock 100000000 2080 21 = 621742367 := wheelUpsilonUpperBlock_step b20 h2101
    have b22 : wheelUpsilonUpperBlock 100000000 2080 22 = 621742367 := wheelUpsilonUpperBlock_step b21 h2102
    have b23 : wheelUpsilonUpperBlock 100000000 2080 23 = 621742367 := wheelUpsilonUpperBlock_step b22 h2103
    have b24 : wheelUpsilonUpperBlock 100000000 2080 24 = 621742367 := wheelUpsilonUpperBlock_step b23 h2104
    have b25 : wheelUpsilonUpperBlock 100000000 2080 25 = 621742367 := wheelUpsilonUpperBlock_step b24 h2105
    have b26 : wheelUpsilonUpperBlock 100000000 2080 26 = 621742367 := wheelUpsilonUpperBlock_step b25 h2106
    have b27 : wheelUpsilonUpperBlock 100000000 2080 27 = 621742367 := wheelUpsilonUpperBlock_step b26 h2107
    have b28 : wheelUpsilonUpperBlock 100000000 2080 28 = 621742367 := wheelUpsilonUpperBlock_step b27 h2108
    have b29 : wheelUpsilonUpperBlock 100000000 2080 29 = 621742367 := wheelUpsilonUpperBlock_step b28 h2109
    have b30 : wheelUpsilonUpperBlock 100000000 2080 30 = 621742367 := wheelUpsilonUpperBlock_step b29 h2110
    have b31 : wheelUpsilonUpperBlock 100000000 2080 31 = 721837154 := wheelUpsilonUpperBlock_step b30 h2111
    have b32 : wheelUpsilonUpperBlock 100000000 2080 32 = 721837154 := wheelUpsilonUpperBlock_step b31 h2112
    exact b32
  ·
    have h2113 : wheelUpsilonUpperTerm 100000000 2113 = 100094697 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2114 : wheelUpsilonUpperTerm 100000000 2114 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2115 : wheelUpsilonUpperTerm 100000000 2115 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2116 : wheelUpsilonUpperTerm 100000000 2116 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2117 : wheelUpsilonUpperTerm 100000000 2117 = 110119048 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2118 : wheelUpsilonUpperTerm 100000000 2118 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2112 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2112 1 = 100094697 := wheelUpsilonUpperBlock_step b0 h2113
    have b2 : wheelUpsilonUpperBlock 100000000 2112 2 = 100094697 := wheelUpsilonUpperBlock_step b1 h2114
    have b3 : wheelUpsilonUpperBlock 100000000 2112 3 = 100094697 := wheelUpsilonUpperBlock_step b2 h2115
    have b4 : wheelUpsilonUpperBlock 100000000 2112 4 = 100094697 := wheelUpsilonUpperBlock_step b3 h2116
    have b5 : wheelUpsilonUpperBlock 100000000 2112 5 = 210213745 := wheelUpsilonUpperBlock_step b4 h2117
    have b6 : wheelUpsilonUpperBlock 100000000 2112 6 = 210213745 := wheelUpsilonUpperBlock_step b5 h2118
    exact b6
  ·
    have h2119 : wheelUpsilonUpperTerm 100000000 2119 = 118106996 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2120 : wheelUpsilonUpperTerm 100000000 2120 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2121 : wheelUpsilonUpperTerm 100000000 2121 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2122 : wheelUpsilonUpperTerm 100000000 2122 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2123 : wheelUpsilonUpperTerm 100000000 2123 = 121250001 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2124 : wheelUpsilonUpperTerm 100000000 2124 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2125 : wheelUpsilonUpperTerm 100000000 2125 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2126 : wheelUpsilonUpperTerm 100000000 2126 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2127 : wheelUpsilonUpperTerm 100000000 2127 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2128 : wheelUpsilonUpperTerm 100000000 2128 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2129 : wheelUpsilonUpperTerm 100000000 2129 = 100093985 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2130 : wheelUpsilonUpperTerm 100000000 2130 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2131 : wheelUpsilonUpperTerm 100000000 2131 = 100093897 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2132 : wheelUpsilonUpperTerm 100000000 2132 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2133 : wheelUpsilonUpperTerm 100000000 2133 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2134 : wheelUpsilonUpperTerm 100000000 2134 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2135 : wheelUpsilonUpperTerm 100000000 2135 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2136 : wheelUpsilonUpperTerm 100000000 2136 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2137 : wheelUpsilonUpperTerm 100000000 2137 = 100093633 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2138 : wheelUpsilonUpperTerm 100000000 2138 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2139 : wheelUpsilonUpperTerm 100000000 2139 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2140 : wheelUpsilonUpperTerm 100000000 2140 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2141 : wheelUpsilonUpperTerm 100000000 2141 = 100093458 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2141] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2142 : wheelUpsilonUpperTerm 100000000 2142 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2143 : wheelUpsilonUpperTerm 100000000 2143 = 100093371 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2143] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2144 : wheelUpsilonUpperTerm 100000000 2144 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2118 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2118 1 = 118106996 := wheelUpsilonUpperBlock_step b0 h2119
    have b2 : wheelUpsilonUpperBlock 100000000 2118 2 = 118106996 := wheelUpsilonUpperBlock_step b1 h2120
    have b3 : wheelUpsilonUpperBlock 100000000 2118 3 = 118106996 := wheelUpsilonUpperBlock_step b2 h2121
    have b4 : wheelUpsilonUpperBlock 100000000 2118 4 = 118106996 := wheelUpsilonUpperBlock_step b3 h2122
    have b5 : wheelUpsilonUpperBlock 100000000 2118 5 = 239356997 := wheelUpsilonUpperBlock_step b4 h2123
    have b6 : wheelUpsilonUpperBlock 100000000 2118 6 = 239356997 := wheelUpsilonUpperBlock_step b5 h2124
    have b7 : wheelUpsilonUpperBlock 100000000 2118 7 = 239356997 := wheelUpsilonUpperBlock_step b6 h2125
    have b8 : wheelUpsilonUpperBlock 100000000 2118 8 = 239356997 := wheelUpsilonUpperBlock_step b7 h2126
    have b9 : wheelUpsilonUpperBlock 100000000 2118 9 = 239356997 := wheelUpsilonUpperBlock_step b8 h2127
    have b10 : wheelUpsilonUpperBlock 100000000 2118 10 = 239356997 := wheelUpsilonUpperBlock_step b9 h2128
    have b11 : wheelUpsilonUpperBlock 100000000 2118 11 = 339450982 := wheelUpsilonUpperBlock_step b10 h2129
    have b12 : wheelUpsilonUpperBlock 100000000 2118 12 = 339450982 := wheelUpsilonUpperBlock_step b11 h2130
    have b13 : wheelUpsilonUpperBlock 100000000 2118 13 = 439544879 := wheelUpsilonUpperBlock_step b12 h2131
    have b14 : wheelUpsilonUpperBlock 100000000 2118 14 = 439544879 := wheelUpsilonUpperBlock_step b13 h2132
    have b15 : wheelUpsilonUpperBlock 100000000 2118 15 = 439544879 := wheelUpsilonUpperBlock_step b14 h2133
    have b16 : wheelUpsilonUpperBlock 100000000 2118 16 = 439544879 := wheelUpsilonUpperBlock_step b15 h2134
    have b17 : wheelUpsilonUpperBlock 100000000 2118 17 = 439544879 := wheelUpsilonUpperBlock_step b16 h2135
    have b18 : wheelUpsilonUpperBlock 100000000 2118 18 = 439544879 := wheelUpsilonUpperBlock_step b17 h2136
    have b19 : wheelUpsilonUpperBlock 100000000 2118 19 = 539638512 := wheelUpsilonUpperBlock_step b18 h2137
    have b20 : wheelUpsilonUpperBlock 100000000 2118 20 = 539638512 := wheelUpsilonUpperBlock_step b19 h2138
    have b21 : wheelUpsilonUpperBlock 100000000 2118 21 = 539638512 := wheelUpsilonUpperBlock_step b20 h2139
    have b22 : wheelUpsilonUpperBlock 100000000 2118 22 = 539638512 := wheelUpsilonUpperBlock_step b21 h2140
    have b23 : wheelUpsilonUpperBlock 100000000 2118 23 = 639731970 := wheelUpsilonUpperBlock_step b22 h2141
    have b24 : wheelUpsilonUpperBlock 100000000 2118 24 = 639731970 := wheelUpsilonUpperBlock_step b23 h2142
    have b25 : wheelUpsilonUpperBlock 100000000 2118 25 = 739825341 := wheelUpsilonUpperBlock_step b24 h2143
    have b26 : wheelUpsilonUpperBlock 100000000 2118 26 = 739825341 := wheelUpsilonUpperBlock_step b25 h2144
    exact b26
  ·
    have h2145 : wheelUpsilonUpperTerm 100000000 2145 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2146 : wheelUpsilonUpperTerm 100000000 2146 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2147 : wheelUpsilonUpperTerm 100000000 2147 = 113095239 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [19,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2148 : wheelUpsilonUpperTerm 100000000 2148 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2149 : wheelUpsilonUpperTerm 100000000 2149 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2150 : wheelUpsilonUpperTerm 100000000 2150 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2151 : wheelUpsilonUpperTerm 100000000 2151 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2152 : wheelUpsilonUpperTerm 100000000 2152 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2153 : wheelUpsilonUpperTerm 100000000 2153 = 100092937 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2154 : wheelUpsilonUpperTerm 100000000 2154 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2155 : wheelUpsilonUpperTerm 100000000 2155 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2156 : wheelUpsilonUpperTerm 100000000 2156 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2157 : wheelUpsilonUpperTerm 100000000 2157 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2158 : wheelUpsilonUpperTerm 100000000 2158 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2159 : wheelUpsilonUpperTerm 100000000 2159 = 114285715 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2160 : wheelUpsilonUpperTerm 100000000 2160 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2161 : wheelUpsilonUpperTerm 100000000 2161 = 100092593 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2161] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2162 : wheelUpsilonUpperTerm 100000000 2162 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2163 : wheelUpsilonUpperTerm 100000000 2163 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2164 : wheelUpsilonUpperTerm 100000000 2164 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2165 : wheelUpsilonUpperTerm 100000000 2165 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2166 : wheelUpsilonUpperTerm 100000000 2166 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2167 : wheelUpsilonUpperTerm 100000000 2167 = 121224490 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2168 : wheelUpsilonUpperTerm 100000000 2168 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2169 : wheelUpsilonUpperTerm 100000000 2169 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2170 : wheelUpsilonUpperTerm 100000000 2170 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2171 : wheelUpsilonUpperTerm 100000000 2171 = 118072290 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2172 : wheelUpsilonUpperTerm 100000000 2172 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2173 : wheelUpsilonUpperTerm 100000000 2173 = 109038462 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [41,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2174 : wheelUpsilonUpperTerm 100000000 2174 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2175 : wheelUpsilonUpperTerm 100000000 2175 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2176 : wheelUpsilonUpperTerm 100000000 2176 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2144 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2144 1 = 0 := wheelUpsilonUpperBlock_step b0 h2145
    have b2 : wheelUpsilonUpperBlock 100000000 2144 2 = 0 := wheelUpsilonUpperBlock_step b1 h2146
    have b3 : wheelUpsilonUpperBlock 100000000 2144 3 = 113095239 := wheelUpsilonUpperBlock_step b2 h2147
    have b4 : wheelUpsilonUpperBlock 100000000 2144 4 = 113095239 := wheelUpsilonUpperBlock_step b3 h2148
    have b5 : wheelUpsilonUpperBlock 100000000 2144 5 = 113095239 := wheelUpsilonUpperBlock_step b4 h2149
    have b6 : wheelUpsilonUpperBlock 100000000 2144 6 = 113095239 := wheelUpsilonUpperBlock_step b5 h2150
    have b7 : wheelUpsilonUpperBlock 100000000 2144 7 = 113095239 := wheelUpsilonUpperBlock_step b6 h2151
    have b8 : wheelUpsilonUpperBlock 100000000 2144 8 = 113095239 := wheelUpsilonUpperBlock_step b7 h2152
    have b9 : wheelUpsilonUpperBlock 100000000 2144 9 = 213188176 := wheelUpsilonUpperBlock_step b8 h2153
    have b10 : wheelUpsilonUpperBlock 100000000 2144 10 = 213188176 := wheelUpsilonUpperBlock_step b9 h2154
    have b11 : wheelUpsilonUpperBlock 100000000 2144 11 = 213188176 := wheelUpsilonUpperBlock_step b10 h2155
    have b12 : wheelUpsilonUpperBlock 100000000 2144 12 = 213188176 := wheelUpsilonUpperBlock_step b11 h2156
    have b13 : wheelUpsilonUpperBlock 100000000 2144 13 = 213188176 := wheelUpsilonUpperBlock_step b12 h2157
    have b14 : wheelUpsilonUpperBlock 100000000 2144 14 = 213188176 := wheelUpsilonUpperBlock_step b13 h2158
    have b15 : wheelUpsilonUpperBlock 100000000 2144 15 = 327473891 := wheelUpsilonUpperBlock_step b14 h2159
    have b16 : wheelUpsilonUpperBlock 100000000 2144 16 = 327473891 := wheelUpsilonUpperBlock_step b15 h2160
    have b17 : wheelUpsilonUpperBlock 100000000 2144 17 = 427566484 := wheelUpsilonUpperBlock_step b16 h2161
    have b18 : wheelUpsilonUpperBlock 100000000 2144 18 = 427566484 := wheelUpsilonUpperBlock_step b17 h2162
    have b19 : wheelUpsilonUpperBlock 100000000 2144 19 = 427566484 := wheelUpsilonUpperBlock_step b18 h2163
    have b20 : wheelUpsilonUpperBlock 100000000 2144 20 = 427566484 := wheelUpsilonUpperBlock_step b19 h2164
    have b21 : wheelUpsilonUpperBlock 100000000 2144 21 = 427566484 := wheelUpsilonUpperBlock_step b20 h2165
    have b22 : wheelUpsilonUpperBlock 100000000 2144 22 = 427566484 := wheelUpsilonUpperBlock_step b21 h2166
    have b23 : wheelUpsilonUpperBlock 100000000 2144 23 = 548790974 := wheelUpsilonUpperBlock_step b22 h2167
    have b24 : wheelUpsilonUpperBlock 100000000 2144 24 = 548790974 := wheelUpsilonUpperBlock_step b23 h2168
    have b25 : wheelUpsilonUpperBlock 100000000 2144 25 = 548790974 := wheelUpsilonUpperBlock_step b24 h2169
    have b26 : wheelUpsilonUpperBlock 100000000 2144 26 = 548790974 := wheelUpsilonUpperBlock_step b25 h2170
    have b27 : wheelUpsilonUpperBlock 100000000 2144 27 = 666863264 := wheelUpsilonUpperBlock_step b26 h2171
    have b28 : wheelUpsilonUpperBlock 100000000 2144 28 = 666863264 := wheelUpsilonUpperBlock_step b27 h2172
    have b29 : wheelUpsilonUpperBlock 100000000 2144 29 = 775901726 := wheelUpsilonUpperBlock_step b28 h2173
    have b30 : wheelUpsilonUpperBlock 100000000 2144 30 = 775901726 := wheelUpsilonUpperBlock_step b29 h2174
    have b31 : wheelUpsilonUpperBlock 100000000 2144 31 = 775901726 := wheelUpsilonUpperBlock_step b30 h2175
    have b32 : wheelUpsilonUpperBlock 100000000 2144 32 = 775901726 := wheelUpsilonUpperBlock_step b31 h2176
    exact b32
  ·
    have h2177 : wheelUpsilonUpperTerm 100000000 2177 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2178 : wheelUpsilonUpperTerm 100000000 2178 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2179 : wheelUpsilonUpperTerm 100000000 2179 = 100091828 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2180 : wheelUpsilonUpperTerm 100000000 2180 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2181 : wheelUpsilonUpperTerm 100000000 2181 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2182 : wheelUpsilonUpperTerm 100000000 2182 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2183 : wheelUpsilonUpperTerm 100000000 2183 = 109195403 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2184 : wheelUpsilonUpperTerm 100000000 2184 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2185 : wheelUpsilonUpperTerm 100000000 2185 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2186 : wheelUpsilonUpperTerm 100000000 2186 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2187 : wheelUpsilonUpperTerm 100000000 2187 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2188 : wheelUpsilonUpperTerm 100000000 2188 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2189 : wheelUpsilonUpperTerm 100000000 2189 = 121212122 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2190 : wheelUpsilonUpperTerm 100000000 2190 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2191 : wheelUpsilonUpperTerm 100000000 2191 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2192 : wheelUpsilonUpperTerm 100000000 2192 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2193 : wheelUpsilonUpperTerm 100000000 2193 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2194 : wheelUpsilonUpperTerm 100000000 2194 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2195 : wheelUpsilonUpperTerm 100000000 2195 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2196 : wheelUpsilonUpperTerm 100000000 2196 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2197 : wheelUpsilonUpperTerm 100000000 2197 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2198 : wheelUpsilonUpperTerm 100000000 2198 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2199 : wheelUpsilonUpperTerm 100000000 2199 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2200 : wheelUpsilonUpperTerm 100000000 2200 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2201 : wheelUpsilonUpperTerm 100000000 2201 = 109714286 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2202 : wheelUpsilonUpperTerm 100000000 2202 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2203 : wheelUpsilonUpperTerm 100000000 2203 = 100090827 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2203] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2204 : wheelUpsilonUpperTerm 100000000 2204 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2205 : wheelUpsilonUpperTerm 100000000 2205 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2206 : wheelUpsilonUpperTerm 100000000 2206 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2207 : wheelUpsilonUpperTerm 100000000 2207 = 100090662 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2207] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2208 : wheelUpsilonUpperTerm 100000000 2208 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2176 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2176 1 = 0 := wheelUpsilonUpperBlock_step b0 h2177
    have b2 : wheelUpsilonUpperBlock 100000000 2176 2 = 0 := wheelUpsilonUpperBlock_step b1 h2178
    have b3 : wheelUpsilonUpperBlock 100000000 2176 3 = 100091828 := wheelUpsilonUpperBlock_step b2 h2179
    have b4 : wheelUpsilonUpperBlock 100000000 2176 4 = 100091828 := wheelUpsilonUpperBlock_step b3 h2180
    have b5 : wheelUpsilonUpperBlock 100000000 2176 5 = 100091828 := wheelUpsilonUpperBlock_step b4 h2181
    have b6 : wheelUpsilonUpperBlock 100000000 2176 6 = 100091828 := wheelUpsilonUpperBlock_step b5 h2182
    have b7 : wheelUpsilonUpperBlock 100000000 2176 7 = 209287231 := wheelUpsilonUpperBlock_step b6 h2183
    have b8 : wheelUpsilonUpperBlock 100000000 2176 8 = 209287231 := wheelUpsilonUpperBlock_step b7 h2184
    have b9 : wheelUpsilonUpperBlock 100000000 2176 9 = 209287231 := wheelUpsilonUpperBlock_step b8 h2185
    have b10 : wheelUpsilonUpperBlock 100000000 2176 10 = 209287231 := wheelUpsilonUpperBlock_step b9 h2186
    have b11 : wheelUpsilonUpperBlock 100000000 2176 11 = 209287231 := wheelUpsilonUpperBlock_step b10 h2187
    have b12 : wheelUpsilonUpperBlock 100000000 2176 12 = 209287231 := wheelUpsilonUpperBlock_step b11 h2188
    have b13 : wheelUpsilonUpperBlock 100000000 2176 13 = 330499353 := wheelUpsilonUpperBlock_step b12 h2189
    have b14 : wheelUpsilonUpperBlock 100000000 2176 14 = 330499353 := wheelUpsilonUpperBlock_step b13 h2190
    have b15 : wheelUpsilonUpperBlock 100000000 2176 15 = 330499353 := wheelUpsilonUpperBlock_step b14 h2191
    have b16 : wheelUpsilonUpperBlock 100000000 2176 16 = 330499353 := wheelUpsilonUpperBlock_step b15 h2192
    have b17 : wheelUpsilonUpperBlock 100000000 2176 17 = 330499353 := wheelUpsilonUpperBlock_step b16 h2193
    have b18 : wheelUpsilonUpperBlock 100000000 2176 18 = 330499353 := wheelUpsilonUpperBlock_step b17 h2194
    have b19 : wheelUpsilonUpperBlock 100000000 2176 19 = 330499353 := wheelUpsilonUpperBlock_step b18 h2195
    have b20 : wheelUpsilonUpperBlock 100000000 2176 20 = 330499353 := wheelUpsilonUpperBlock_step b19 h2196
    have b21 : wheelUpsilonUpperBlock 100000000 2176 21 = 330499353 := wheelUpsilonUpperBlock_step b20 h2197
    have b22 : wheelUpsilonUpperBlock 100000000 2176 22 = 330499353 := wheelUpsilonUpperBlock_step b21 h2198
    have b23 : wheelUpsilonUpperBlock 100000000 2176 23 = 330499353 := wheelUpsilonUpperBlock_step b22 h2199
    have b24 : wheelUpsilonUpperBlock 100000000 2176 24 = 330499353 := wheelUpsilonUpperBlock_step b23 h2200
    have b25 : wheelUpsilonUpperBlock 100000000 2176 25 = 440213639 := wheelUpsilonUpperBlock_step b24 h2201
    have b26 : wheelUpsilonUpperBlock 100000000 2176 26 = 440213639 := wheelUpsilonUpperBlock_step b25 h2202
    have b27 : wheelUpsilonUpperBlock 100000000 2176 27 = 540304466 := wheelUpsilonUpperBlock_step b26 h2203
    have b28 : wheelUpsilonUpperBlock 100000000 2176 28 = 540304466 := wheelUpsilonUpperBlock_step b27 h2204
    have b29 : wheelUpsilonUpperBlock 100000000 2176 29 = 540304466 := wheelUpsilonUpperBlock_step b28 h2205
    have b30 : wheelUpsilonUpperBlock 100000000 2176 30 = 540304466 := wheelUpsilonUpperBlock_step b29 h2206
    have b31 : wheelUpsilonUpperBlock 100000000 2176 31 = 640395128 := wheelUpsilonUpperBlock_step b30 h2207
    have b32 : wheelUpsilonUpperBlock 100000000 2176 32 = 640395128 := wheelUpsilonUpperBlock_step b31 h2208
    exact b32
  ·
    have h2209 : wheelUpsilonUpperTerm 100000000 2209 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [47,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2210 : wheelUpsilonUpperTerm 100000000 2210 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2211 : wheelUpsilonUpperTerm 100000000 2211 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2212 : wheelUpsilonUpperTerm 100000000 2212 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2213 : wheelUpsilonUpperTerm 100000000 2213 = 100090416 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2214 : wheelUpsilonUpperTerm 100000000 2214 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2215 : wheelUpsilonUpperTerm 100000000 2215 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2216 : wheelUpsilonUpperTerm 100000000 2216 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2217 : wheelUpsilonUpperTerm 100000000 2217 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2218 : wheelUpsilonUpperTerm 100000000 2218 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2219 : wheelUpsilonUpperTerm 100000000 2219 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2220 : wheelUpsilonUpperTerm 100000000 2220 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2221 : wheelUpsilonUpperTerm 100000000 2221 = 100090091 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2221] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2222 : wheelUpsilonUpperTerm 100000000 2222 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2223 : wheelUpsilonUpperTerm 100000000 2223 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2224 : wheelUpsilonUpperTerm 100000000 2224 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2225 : wheelUpsilonUpperTerm 100000000 2225 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2226 : wheelUpsilonUpperTerm 100000000 2226 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2227 : wheelUpsilonUpperTerm 100000000 2227 = 114230770 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [17,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2228 : wheelUpsilonUpperTerm 100000000 2228 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2229 : wheelUpsilonUpperTerm 100000000 2229 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2230 : wheelUpsilonUpperTerm 100000000 2230 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2231 : wheelUpsilonUpperTerm 100000000 2231 = 111363637 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [23,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2232 : wheelUpsilonUpperTerm 100000000 2232 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2233 : wheelUpsilonUpperTerm 100000000 2233 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2234 : wheelUpsilonUpperTerm 100000000 2234 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2235 : wheelUpsilonUpperTerm 100000000 2235 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2236 : wheelUpsilonUpperTerm 100000000 2236 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2237 : wheelUpsilonUpperTerm 100000000 2237 = 100089446 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2238 : wheelUpsilonUpperTerm 100000000 2238 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2239 : wheelUpsilonUpperTerm 100000000 2239 = 100089366 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2240 : wheelUpsilonUpperTerm 100000000 2240 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2208 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2208 1 = 0 := wheelUpsilonUpperBlock_step b0 h2209
    have b2 : wheelUpsilonUpperBlock 100000000 2208 2 = 0 := wheelUpsilonUpperBlock_step b1 h2210
    have b3 : wheelUpsilonUpperBlock 100000000 2208 3 = 0 := wheelUpsilonUpperBlock_step b2 h2211
    have b4 : wheelUpsilonUpperBlock 100000000 2208 4 = 0 := wheelUpsilonUpperBlock_step b3 h2212
    have b5 : wheelUpsilonUpperBlock 100000000 2208 5 = 100090416 := wheelUpsilonUpperBlock_step b4 h2213
    have b6 : wheelUpsilonUpperBlock 100000000 2208 6 = 100090416 := wheelUpsilonUpperBlock_step b5 h2214
    have b7 : wheelUpsilonUpperBlock 100000000 2208 7 = 100090416 := wheelUpsilonUpperBlock_step b6 h2215
    have b8 : wheelUpsilonUpperBlock 100000000 2208 8 = 100090416 := wheelUpsilonUpperBlock_step b7 h2216
    have b9 : wheelUpsilonUpperBlock 100000000 2208 9 = 100090416 := wheelUpsilonUpperBlock_step b8 h2217
    have b10 : wheelUpsilonUpperBlock 100000000 2208 10 = 100090416 := wheelUpsilonUpperBlock_step b9 h2218
    have b11 : wheelUpsilonUpperBlock 100000000 2208 11 = 100090416 := wheelUpsilonUpperBlock_step b10 h2219
    have b12 : wheelUpsilonUpperBlock 100000000 2208 12 = 100090416 := wheelUpsilonUpperBlock_step b11 h2220
    have b13 : wheelUpsilonUpperBlock 100000000 2208 13 = 200180507 := wheelUpsilonUpperBlock_step b12 h2221
    have b14 : wheelUpsilonUpperBlock 100000000 2208 14 = 200180507 := wheelUpsilonUpperBlock_step b13 h2222
    have b15 : wheelUpsilonUpperBlock 100000000 2208 15 = 200180507 := wheelUpsilonUpperBlock_step b14 h2223
    have b16 : wheelUpsilonUpperBlock 100000000 2208 16 = 200180507 := wheelUpsilonUpperBlock_step b15 h2224
    have b17 : wheelUpsilonUpperBlock 100000000 2208 17 = 200180507 := wheelUpsilonUpperBlock_step b16 h2225
    have b18 : wheelUpsilonUpperBlock 100000000 2208 18 = 200180507 := wheelUpsilonUpperBlock_step b17 h2226
    have b19 : wheelUpsilonUpperBlock 100000000 2208 19 = 314411277 := wheelUpsilonUpperBlock_step b18 h2227
    have b20 : wheelUpsilonUpperBlock 100000000 2208 20 = 314411277 := wheelUpsilonUpperBlock_step b19 h2228
    have b21 : wheelUpsilonUpperBlock 100000000 2208 21 = 314411277 := wheelUpsilonUpperBlock_step b20 h2229
    have b22 : wheelUpsilonUpperBlock 100000000 2208 22 = 314411277 := wheelUpsilonUpperBlock_step b21 h2230
    have b23 : wheelUpsilonUpperBlock 100000000 2208 23 = 425774914 := wheelUpsilonUpperBlock_step b22 h2231
    have b24 : wheelUpsilonUpperBlock 100000000 2208 24 = 425774914 := wheelUpsilonUpperBlock_step b23 h2232
    have b25 : wheelUpsilonUpperBlock 100000000 2208 25 = 425774914 := wheelUpsilonUpperBlock_step b24 h2233
    have b26 : wheelUpsilonUpperBlock 100000000 2208 26 = 425774914 := wheelUpsilonUpperBlock_step b25 h2234
    have b27 : wheelUpsilonUpperBlock 100000000 2208 27 = 425774914 := wheelUpsilonUpperBlock_step b26 h2235
    have b28 : wheelUpsilonUpperBlock 100000000 2208 28 = 425774914 := wheelUpsilonUpperBlock_step b27 h2236
    have b29 : wheelUpsilonUpperBlock 100000000 2208 29 = 525864360 := wheelUpsilonUpperBlock_step b28 h2237
    have b30 : wheelUpsilonUpperBlock 100000000 2208 30 = 525864360 := wheelUpsilonUpperBlock_step b29 h2238
    have b31 : wheelUpsilonUpperBlock 100000000 2208 31 = 625953726 := wheelUpsilonUpperBlock_step b30 h2239
    have b32 : wheelUpsilonUpperBlock 100000000 2208 32 = 625953726 := wheelUpsilonUpperBlock_step b31 h2240
    exact b32
  ·
    have h2241 : wheelUpsilonUpperTerm 100000000 2241 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2242 : wheelUpsilonUpperTerm 100000000 2242 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2243 : wheelUpsilonUpperTerm 100000000 2243 = 100089207 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2243] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2244 : wheelUpsilonUpperTerm 100000000 2244 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2245 : wheelUpsilonUpperTerm 100000000 2245 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2246 : wheelUpsilonUpperTerm 100000000 2246 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2247 : wheelUpsilonUpperTerm 100000000 2247 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2248 : wheelUpsilonUpperTerm 100000000 2248 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2249 : wheelUpsilonUpperTerm 100000000 2249 = 118023256 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [13,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2250 : wheelUpsilonUpperTerm 100000000 2250 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2251 : wheelUpsilonUpperTerm 100000000 2251 = 100088889 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2252 : wheelUpsilonUpperTerm 100000000 2252 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2253 : wheelUpsilonUpperTerm 100000000 2253 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2254 : wheelUpsilonUpperTerm 100000000 2254 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2255 : wheelUpsilonUpperTerm 100000000 2255 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2256 : wheelUpsilonUpperTerm 100000000 2256 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2257 : wheelUpsilonUpperTerm 100000000 2257 = 109074075 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [37,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2258 : wheelUpsilonUpperTerm 100000000 2258 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2259 : wheelUpsilonUpperTerm 100000000 2259 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2260 : wheelUpsilonUpperTerm 100000000 2260 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2261 : wheelUpsilonUpperTerm 100000000 2261 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2262 : wheelUpsilonUpperTerm 100000000 2262 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2263 : wheelUpsilonUpperTerm 100000000 2263 = 109629630 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [31,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2264 : wheelUpsilonUpperTerm 100000000 2264 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2265 : wheelUpsilonUpperTerm 100000000 2265 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2266 : wheelUpsilonUpperTerm 100000000 2266 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2267 : wheelUpsilonUpperTerm 100000000 2267 = 100088262 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2267] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2268 : wheelUpsilonUpperTerm 100000000 2268 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2269 : wheelUpsilonUpperTerm 100000000 2269 = 100088184 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2270 : wheelUpsilonUpperTerm 100000000 2270 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2271 : wheelUpsilonUpperTerm 100000000 2271 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2272 : wheelUpsilonUpperTerm 100000000 2272 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2240 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2240 1 = 0 := wheelUpsilonUpperBlock_step b0 h2241
    have b2 : wheelUpsilonUpperBlock 100000000 2240 2 = 0 := wheelUpsilonUpperBlock_step b1 h2242
    have b3 : wheelUpsilonUpperBlock 100000000 2240 3 = 100089207 := wheelUpsilonUpperBlock_step b2 h2243
    have b4 : wheelUpsilonUpperBlock 100000000 2240 4 = 100089207 := wheelUpsilonUpperBlock_step b3 h2244
    have b5 : wheelUpsilonUpperBlock 100000000 2240 5 = 100089207 := wheelUpsilonUpperBlock_step b4 h2245
    have b6 : wheelUpsilonUpperBlock 100000000 2240 6 = 100089207 := wheelUpsilonUpperBlock_step b5 h2246
    have b7 : wheelUpsilonUpperBlock 100000000 2240 7 = 100089207 := wheelUpsilonUpperBlock_step b6 h2247
    have b8 : wheelUpsilonUpperBlock 100000000 2240 8 = 100089207 := wheelUpsilonUpperBlock_step b7 h2248
    have b9 : wheelUpsilonUpperBlock 100000000 2240 9 = 218112463 := wheelUpsilonUpperBlock_step b8 h2249
    have b10 : wheelUpsilonUpperBlock 100000000 2240 10 = 218112463 := wheelUpsilonUpperBlock_step b9 h2250
    have b11 : wheelUpsilonUpperBlock 100000000 2240 11 = 318201352 := wheelUpsilonUpperBlock_step b10 h2251
    have b12 : wheelUpsilonUpperBlock 100000000 2240 12 = 318201352 := wheelUpsilonUpperBlock_step b11 h2252
    have b13 : wheelUpsilonUpperBlock 100000000 2240 13 = 318201352 := wheelUpsilonUpperBlock_step b12 h2253
    have b14 : wheelUpsilonUpperBlock 100000000 2240 14 = 318201352 := wheelUpsilonUpperBlock_step b13 h2254
    have b15 : wheelUpsilonUpperBlock 100000000 2240 15 = 318201352 := wheelUpsilonUpperBlock_step b14 h2255
    have b16 : wheelUpsilonUpperBlock 100000000 2240 16 = 318201352 := wheelUpsilonUpperBlock_step b15 h2256
    have b17 : wheelUpsilonUpperBlock 100000000 2240 17 = 427275427 := wheelUpsilonUpperBlock_step b16 h2257
    have b18 : wheelUpsilonUpperBlock 100000000 2240 18 = 427275427 := wheelUpsilonUpperBlock_step b17 h2258
    have b19 : wheelUpsilonUpperBlock 100000000 2240 19 = 427275427 := wheelUpsilonUpperBlock_step b18 h2259
    have b20 : wheelUpsilonUpperBlock 100000000 2240 20 = 427275427 := wheelUpsilonUpperBlock_step b19 h2260
    have b21 : wheelUpsilonUpperBlock 100000000 2240 21 = 427275427 := wheelUpsilonUpperBlock_step b20 h2261
    have b22 : wheelUpsilonUpperBlock 100000000 2240 22 = 427275427 := wheelUpsilonUpperBlock_step b21 h2262
    have b23 : wheelUpsilonUpperBlock 100000000 2240 23 = 536905057 := wheelUpsilonUpperBlock_step b22 h2263
    have b24 : wheelUpsilonUpperBlock 100000000 2240 24 = 536905057 := wheelUpsilonUpperBlock_step b23 h2264
    have b25 : wheelUpsilonUpperBlock 100000000 2240 25 = 536905057 := wheelUpsilonUpperBlock_step b24 h2265
    have b26 : wheelUpsilonUpperBlock 100000000 2240 26 = 536905057 := wheelUpsilonUpperBlock_step b25 h2266
    have b27 : wheelUpsilonUpperBlock 100000000 2240 27 = 636993319 := wheelUpsilonUpperBlock_step b26 h2267
    have b28 : wheelUpsilonUpperBlock 100000000 2240 28 = 636993319 := wheelUpsilonUpperBlock_step b27 h2268
    have b29 : wheelUpsilonUpperBlock 100000000 2240 29 = 737081503 := wheelUpsilonUpperBlock_step b28 h2269
    have b30 : wheelUpsilonUpperBlock 100000000 2240 30 = 737081503 := wheelUpsilonUpperBlock_step b29 h2270
    have b31 : wheelUpsilonUpperBlock 100000000 2240 31 = 737081503 := wheelUpsilonUpperBlock_step b30 h2271
    have b32 : wheelUpsilonUpperBlock 100000000 2240 32 = 737081503 := wheelUpsilonUpperBlock_step b31 h2272
    exact b32
  ·
    have h2273 : wheelUpsilonUpperTerm 100000000 2273 = 100088029 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2273] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2274 : wheelUpsilonUpperTerm 100000000 2274 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2275 : wheelUpsilonUpperTerm 100000000 2275 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2276 : wheelUpsilonUpperTerm 100000000 2276 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2277 : wheelUpsilonUpperTerm 100000000 2277 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2278 : wheelUpsilonUpperTerm 100000000 2278 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2279 : wheelUpsilonUpperTerm 100000000 2279 = 108791209 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [43,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2280 : wheelUpsilonUpperTerm 100000000 2280 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2281 : wheelUpsilonUpperTerm 100000000 2281 = 100087720 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2282 : wheelUpsilonUpperTerm 100000000 2282 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2283 : wheelUpsilonUpperTerm 100000000 2283 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2284 : wheelUpsilonUpperTerm 100000000 2284 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2285 : wheelUpsilonUpperTerm 100000000 2285 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2286 : wheelUpsilonUpperTerm 100000000 2286 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2287 : wheelUpsilonUpperTerm 100000000 2287 = 100087490 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2287] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2288 : wheelUpsilonUpperTerm 100000000 2288 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2289 : wheelUpsilonUpperTerm 100000000 2289 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2290 : wheelUpsilonUpperTerm 100000000 2290 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2291 : wheelUpsilonUpperTerm 100000000 2291 = 109890110 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [29,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2292 : wheelUpsilonUpperTerm 100000000 2292 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2293 : wheelUpsilonUpperTerm 100000000 2293 = 100087261 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2294 : wheelUpsilonUpperTerm 100000000 2294 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2295 : wheelUpsilonUpperTerm 100000000 2295 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2296 : wheelUpsilonUpperTerm 100000000 2296 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2297 : wheelUpsilonUpperTerm 100000000 2297 = 100087109 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [2297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2298 : wheelUpsilonUpperTerm 100000000 2298 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2299 : wheelUpsilonUpperTerm 100000000 2299 = 0 := by
      rw [wheelUpsilonUpperTerm_of_coprime _ _ (by decide)]
      rw [upsilonUpperTerm_of_factors _ _ [11,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2300 : wheelUpsilonUpperTerm 100000000 2300 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2301 : wheelUpsilonUpperTerm 100000000 2301 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2302 : wheelUpsilonUpperTerm 100000000 2302 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2303 : wheelUpsilonUpperTerm 100000000 2303 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have h2304 : wheelUpsilonUpperTerm 100000000 2304 = 0 := by
      exact wheelUpsilonUpperTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelUpsilonUpperBlock 100000000 2272 0 = 0 := by rw [wheelUpsilonUpperBlock]
    have b1 : wheelUpsilonUpperBlock 100000000 2272 1 = 100088029 := wheelUpsilonUpperBlock_step b0 h2273
    have b2 : wheelUpsilonUpperBlock 100000000 2272 2 = 100088029 := wheelUpsilonUpperBlock_step b1 h2274
    have b3 : wheelUpsilonUpperBlock 100000000 2272 3 = 100088029 := wheelUpsilonUpperBlock_step b2 h2275
    have b4 : wheelUpsilonUpperBlock 100000000 2272 4 = 100088029 := wheelUpsilonUpperBlock_step b3 h2276
    have b5 : wheelUpsilonUpperBlock 100000000 2272 5 = 100088029 := wheelUpsilonUpperBlock_step b4 h2277
    have b6 : wheelUpsilonUpperBlock 100000000 2272 6 = 100088029 := wheelUpsilonUpperBlock_step b5 h2278
    have b7 : wheelUpsilonUpperBlock 100000000 2272 7 = 208879238 := wheelUpsilonUpperBlock_step b6 h2279
    have b8 : wheelUpsilonUpperBlock 100000000 2272 8 = 208879238 := wheelUpsilonUpperBlock_step b7 h2280
    have b9 : wheelUpsilonUpperBlock 100000000 2272 9 = 308966958 := wheelUpsilonUpperBlock_step b8 h2281
    have b10 : wheelUpsilonUpperBlock 100000000 2272 10 = 308966958 := wheelUpsilonUpperBlock_step b9 h2282
    have b11 : wheelUpsilonUpperBlock 100000000 2272 11 = 308966958 := wheelUpsilonUpperBlock_step b10 h2283
    have b12 : wheelUpsilonUpperBlock 100000000 2272 12 = 308966958 := wheelUpsilonUpperBlock_step b11 h2284
    have b13 : wheelUpsilonUpperBlock 100000000 2272 13 = 308966958 := wheelUpsilonUpperBlock_step b12 h2285
    have b14 : wheelUpsilonUpperBlock 100000000 2272 14 = 308966958 := wheelUpsilonUpperBlock_step b13 h2286
    have b15 : wheelUpsilonUpperBlock 100000000 2272 15 = 409054448 := wheelUpsilonUpperBlock_step b14 h2287
    have b16 : wheelUpsilonUpperBlock 100000000 2272 16 = 409054448 := wheelUpsilonUpperBlock_step b15 h2288
    have b17 : wheelUpsilonUpperBlock 100000000 2272 17 = 409054448 := wheelUpsilonUpperBlock_step b16 h2289
    have b18 : wheelUpsilonUpperBlock 100000000 2272 18 = 409054448 := wheelUpsilonUpperBlock_step b17 h2290
    have b19 : wheelUpsilonUpperBlock 100000000 2272 19 = 518944558 := wheelUpsilonUpperBlock_step b18 h2291
    have b20 : wheelUpsilonUpperBlock 100000000 2272 20 = 518944558 := wheelUpsilonUpperBlock_step b19 h2292
    have b21 : wheelUpsilonUpperBlock 100000000 2272 21 = 619031819 := wheelUpsilonUpperBlock_step b20 h2293
    have b22 : wheelUpsilonUpperBlock 100000000 2272 22 = 619031819 := wheelUpsilonUpperBlock_step b21 h2294
    have b23 : wheelUpsilonUpperBlock 100000000 2272 23 = 619031819 := wheelUpsilonUpperBlock_step b22 h2295
    have b24 : wheelUpsilonUpperBlock 100000000 2272 24 = 619031819 := wheelUpsilonUpperBlock_step b23 h2296
    have b25 : wheelUpsilonUpperBlock 100000000 2272 25 = 719118928 := wheelUpsilonUpperBlock_step b24 h2297
    have b26 : wheelUpsilonUpperBlock 100000000 2272 26 = 719118928 := wheelUpsilonUpperBlock_step b25 h2298
    have b27 : wheelUpsilonUpperBlock 100000000 2272 27 = 719118928 := wheelUpsilonUpperBlock_step b26 h2299
    have b28 : wheelUpsilonUpperBlock 100000000 2272 28 = 719118928 := wheelUpsilonUpperBlock_step b27 h2300
    have b29 : wheelUpsilonUpperBlock 100000000 2272 29 = 719118928 := wheelUpsilonUpperBlock_step b28 h2301
    have b30 : wheelUpsilonUpperBlock 100000000 2272 30 = 719118928 := wheelUpsilonUpperBlock_step b29 h2302
    have b31 : wheelUpsilonUpperBlock 100000000 2272 31 = 719118928 := wheelUpsilonUpperBlock_step b30 h2303
    have b32 : wheelUpsilonUpperBlock 100000000 2272 32 = 719118928 := wheelUpsilonUpperBlock_step b31 h2304
    exact b32

end Subcubic.Wheel210.UpsilonFinite
