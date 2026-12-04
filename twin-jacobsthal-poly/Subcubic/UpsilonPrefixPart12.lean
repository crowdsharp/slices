import Subcubic.UpsilonPrefixPart10

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_12 :
    upsilonUpperBlock 100000000 2080 32 = 2168703273 ∧
    upsilonUpperBlock 100000000 2112 32 = 1861997999 ∧
    upsilonUpperBlock 100000000 2144 26 = 1876840418 ∧
    upsilonUpperBlock 100000000 2170 6 = 227110752 ∧
    upsilonUpperBlock 100000000 2176 32 = 1878091526 ∧
    upsilonUpperBlock 100000000 2208 32 = 2034646121 ∧
    upsilonUpperBlock 100000000 2240 32 = 2220178364 ∧
    upsilonUpperBlock 100000000 2272 32 = 1583287389 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2081 : upsilonUpperTerm 100000000 2081 = 100096154 := by
      rw [upsilonUpperTerm_of_factors _ _ [2081] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2082 : upsilonUpperTerm 100000000 2082 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2083 : upsilonUpperTerm 100000000 2083 = 100096062 := by
      rw [upsilonUpperTerm_of_factors _ _ [2083] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2084 : upsilonUpperTerm 100000000 2084 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2085 : upsilonUpperTerm 100000000 2085 = 304347827 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2086 : upsilonUpperTerm 100000000 2086 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2087 : upsilonUpperTerm 100000000 2087 = 100095878 := by
      rw [upsilonUpperTerm_of_factors _ _ [2087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2088 : upsilonUpperTerm 100000000 2088 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2089 : upsilonUpperTerm 100000000 2089 = 100095786 := by
      rw [upsilonUpperTerm_of_factors _ _ [2089] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2090 : upsilonUpperTerm 100000000 2090 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2091 : upsilonUpperTerm 100000000 2091 = 236250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2092 : upsilonUpperTerm 100000000 2092 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2093 : upsilonUpperTerm 100000000 2093 = 169696970 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2094 : upsilonUpperTerm 100000000 2094 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2095 : upsilonUpperTerm 100000000 2095 = 150717704 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2096 : upsilonUpperTerm 100000000 2096 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2097 : upsilonUpperTerm 100000000 2097 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2098 : upsilonUpperTerm 100000000 2098 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2099 : upsilonUpperTerm 100000000 2099 = 100095329 := by
      rw [upsilonUpperTerm_of_factors _ _ [2099] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2100 : upsilonUpperTerm 100000000 2100 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2101 : upsilonUpperTerm 100000000 2101 = 121263158 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2102 : upsilonUpperTerm 100000000 2102 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2103 : upsilonUpperTerm 100000000 2103 = 200571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2104 : upsilonUpperTerm 100000000 2104 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2105 : upsilonUpperTerm 100000000 2105 = 150714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2106 : upsilonUpperTerm 100000000 2106 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2107 : upsilonUpperTerm 100000000 2107 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2108 : upsilonUpperTerm 100000000 2108 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2109 : upsilonUpperTerm 100000000 2109 = 234567902 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2110 : upsilonUpperTerm 100000000 2110 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2111 : upsilonUpperTerm 100000000 2111 = 100094787 := by
      rw [upsilonUpperTerm_of_factors _ _ [2111] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2112 : upsilonUpperTerm 100000000 2112 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2080 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2080 1 = 100096154 := upsilonUpperBlock_step b0 h2081
    have b2 : upsilonUpperBlock 100000000 2080 2 = 100096154 := upsilonUpperBlock_step b1 h2082
    have b3 : upsilonUpperBlock 100000000 2080 3 = 200192216 := upsilonUpperBlock_step b2 h2083
    have b4 : upsilonUpperBlock 100000000 2080 4 = 200192216 := upsilonUpperBlock_step b3 h2084
    have b5 : upsilonUpperBlock 100000000 2080 5 = 504540043 := upsilonUpperBlock_step b4 h2085
    have b6 : upsilonUpperBlock 100000000 2080 6 = 504540043 := upsilonUpperBlock_step b5 h2086
    have b7 : upsilonUpperBlock 100000000 2080 7 = 604635921 := upsilonUpperBlock_step b6 h2087
    have b8 : upsilonUpperBlock 100000000 2080 8 = 604635921 := upsilonUpperBlock_step b7 h2088
    have b9 : upsilonUpperBlock 100000000 2080 9 = 704731707 := upsilonUpperBlock_step b8 h2089
    have b10 : upsilonUpperBlock 100000000 2080 10 = 704731707 := upsilonUpperBlock_step b9 h2090
    have b11 : upsilonUpperBlock 100000000 2080 11 = 940981708 := upsilonUpperBlock_step b10 h2091
    have b12 : upsilonUpperBlock 100000000 2080 12 = 940981708 := upsilonUpperBlock_step b11 h2092
    have b13 : upsilonUpperBlock 100000000 2080 13 = 1110678678 := upsilonUpperBlock_step b12 h2093
    have b14 : upsilonUpperBlock 100000000 2080 14 = 1110678678 := upsilonUpperBlock_step b13 h2094
    have b15 : upsilonUpperBlock 100000000 2080 15 = 1261396382 := upsilonUpperBlock_step b14 h2095
    have b16 : upsilonUpperBlock 100000000 2080 16 = 1261396382 := upsilonUpperBlock_step b15 h2096
    have b17 : upsilonUpperBlock 100000000 2080 17 = 1261396382 := upsilonUpperBlock_step b16 h2097
    have b18 : upsilonUpperBlock 100000000 2080 18 = 1261396382 := upsilonUpperBlock_step b17 h2098
    have b19 : upsilonUpperBlock 100000000 2080 19 = 1361491711 := upsilonUpperBlock_step b18 h2099
    have b20 : upsilonUpperBlock 100000000 2080 20 = 1361491711 := upsilonUpperBlock_step b19 h2100
    have b21 : upsilonUpperBlock 100000000 2080 21 = 1482754869 := upsilonUpperBlock_step b20 h2101
    have b22 : upsilonUpperBlock 100000000 2080 22 = 1482754869 := upsilonUpperBlock_step b21 h2102
    have b23 : upsilonUpperBlock 100000000 2080 23 = 1683326298 := upsilonUpperBlock_step b22 h2103
    have b24 : upsilonUpperBlock 100000000 2080 24 = 1683326298 := upsilonUpperBlock_step b23 h2104
    have b25 : upsilonUpperBlock 100000000 2080 25 = 1834040584 := upsilonUpperBlock_step b24 h2105
    have b26 : upsilonUpperBlock 100000000 2080 26 = 1834040584 := upsilonUpperBlock_step b25 h2106
    have b27 : upsilonUpperBlock 100000000 2080 27 = 1834040584 := upsilonUpperBlock_step b26 h2107
    have b28 : upsilonUpperBlock 100000000 2080 28 = 1834040584 := upsilonUpperBlock_step b27 h2108
    have b29 : upsilonUpperBlock 100000000 2080 29 = 2068608486 := upsilonUpperBlock_step b28 h2109
    have b30 : upsilonUpperBlock 100000000 2080 30 = 2068608486 := upsilonUpperBlock_step b29 h2110
    have b31 : upsilonUpperBlock 100000000 2080 31 = 2168703273 := upsilonUpperBlock_step b30 h2111
    have b32 : upsilonUpperBlock 100000000 2080 32 = 2168703273 := upsilonUpperBlock_step b31 h2112
    exact b32
  ·
    have h2113 : upsilonUpperTerm 100000000 2113 = 100094697 := by
      rw [upsilonUpperTerm_of_factors _ _ [2113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2114 : upsilonUpperTerm 100000000 2114 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2115 : upsilonUpperTerm 100000000 2115 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2116 : upsilonUpperTerm 100000000 2116 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2117 : upsilonUpperTerm 100000000 2117 = 110119048 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2118 : upsilonUpperTerm 100000000 2118 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2119 : upsilonUpperTerm 100000000 2119 = 118106996 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2120 : upsilonUpperTerm 100000000 2120 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2121 : upsilonUpperTerm 100000000 2121 = 272000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2122 : upsilonUpperTerm 100000000 2122 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2123 : upsilonUpperTerm 100000000 2123 = 121250001 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2124 : upsilonUpperTerm 100000000 2124 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2125 : upsilonUpperTerm 100000000 2125 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2126 : upsilonUpperTerm 100000000 2126 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2127 : upsilonUpperTerm 100000000 2127 = 200564972 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2128 : upsilonUpperTerm 100000000 2128 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2129 : upsilonUpperTerm 100000000 2129 = 100093985 := by
      rw [upsilonUpperTerm_of_factors _ _ [2129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2130 : upsilonUpperTerm 100000000 2130 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2131 : upsilonUpperTerm 100000000 2131 = 100093897 := by
      rw [upsilonUpperTerm_of_factors _ _ [2131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2132 : upsilonUpperTerm 100000000 2132 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2133 : upsilonUpperTerm 100000000 2133 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2134 : upsilonUpperTerm 100000000 2134 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2135 : upsilonUpperTerm 100000000 2135 = 206666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2136 : upsilonUpperTerm 100000000 2136 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2137 : upsilonUpperTerm 100000000 2137 = 100093633 := by
      rw [upsilonUpperTerm_of_factors _ _ [2137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2138 : upsilonUpperTerm 100000000 2138 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2139 : upsilonUpperTerm 100000000 2139 = 232727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2140 : upsilonUpperTerm 100000000 2140 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2141 : upsilonUpperTerm 100000000 2141 = 100093458 := by
      rw [upsilonUpperTerm_of_factors _ _ [2141] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2142 : upsilonUpperTerm 100000000 2142 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2143 : upsilonUpperTerm 100000000 2143 = 100093371 := by
      rw [upsilonUpperTerm_of_factors _ _ [2143] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2144 : upsilonUpperTerm 100000000 2144 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2112 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2112 1 = 100094697 := upsilonUpperBlock_step b0 h2113
    have b2 : upsilonUpperBlock 100000000 2112 2 = 100094697 := upsilonUpperBlock_step b1 h2114
    have b3 : upsilonUpperBlock 100000000 2112 3 = 100094697 := upsilonUpperBlock_step b2 h2115
    have b4 : upsilonUpperBlock 100000000 2112 4 = 100094697 := upsilonUpperBlock_step b3 h2116
    have b5 : upsilonUpperBlock 100000000 2112 5 = 210213745 := upsilonUpperBlock_step b4 h2117
    have b6 : upsilonUpperBlock 100000000 2112 6 = 210213745 := upsilonUpperBlock_step b5 h2118
    have b7 : upsilonUpperBlock 100000000 2112 7 = 328320741 := upsilonUpperBlock_step b6 h2119
    have b8 : upsilonUpperBlock 100000000 2112 8 = 328320741 := upsilonUpperBlock_step b7 h2120
    have b9 : upsilonUpperBlock 100000000 2112 9 = 600320742 := upsilonUpperBlock_step b8 h2121
    have b10 : upsilonUpperBlock 100000000 2112 10 = 600320742 := upsilonUpperBlock_step b9 h2122
    have b11 : upsilonUpperBlock 100000000 2112 11 = 721570743 := upsilonUpperBlock_step b10 h2123
    have b12 : upsilonUpperBlock 100000000 2112 12 = 721570743 := upsilonUpperBlock_step b11 h2124
    have b13 : upsilonUpperBlock 100000000 2112 13 = 721570743 := upsilonUpperBlock_step b12 h2125
    have b14 : upsilonUpperBlock 100000000 2112 14 = 721570743 := upsilonUpperBlock_step b13 h2126
    have b15 : upsilonUpperBlock 100000000 2112 15 = 922135715 := upsilonUpperBlock_step b14 h2127
    have b16 : upsilonUpperBlock 100000000 2112 16 = 922135715 := upsilonUpperBlock_step b15 h2128
    have b17 : upsilonUpperBlock 100000000 2112 17 = 1022229700 := upsilonUpperBlock_step b16 h2129
    have b18 : upsilonUpperBlock 100000000 2112 18 = 1022229700 := upsilonUpperBlock_step b17 h2130
    have b19 : upsilonUpperBlock 100000000 2112 19 = 1122323597 := upsilonUpperBlock_step b18 h2131
    have b20 : upsilonUpperBlock 100000000 2112 20 = 1122323597 := upsilonUpperBlock_step b19 h2132
    have b21 : upsilonUpperBlock 100000000 2112 21 = 1122323597 := upsilonUpperBlock_step b20 h2133
    have b22 : upsilonUpperBlock 100000000 2112 22 = 1122323597 := upsilonUpperBlock_step b21 h2134
    have b23 : upsilonUpperBlock 100000000 2112 23 = 1328990264 := upsilonUpperBlock_step b22 h2135
    have b24 : upsilonUpperBlock 100000000 2112 24 = 1328990264 := upsilonUpperBlock_step b23 h2136
    have b25 : upsilonUpperBlock 100000000 2112 25 = 1429083897 := upsilonUpperBlock_step b24 h2137
    have b26 : upsilonUpperBlock 100000000 2112 26 = 1429083897 := upsilonUpperBlock_step b25 h2138
    have b27 : upsilonUpperBlock 100000000 2112 27 = 1661811170 := upsilonUpperBlock_step b26 h2139
    have b28 : upsilonUpperBlock 100000000 2112 28 = 1661811170 := upsilonUpperBlock_step b27 h2140
    have b29 : upsilonUpperBlock 100000000 2112 29 = 1761904628 := upsilonUpperBlock_step b28 h2141
    have b30 : upsilonUpperBlock 100000000 2112 30 = 1761904628 := upsilonUpperBlock_step b29 h2142
    have b31 : upsilonUpperBlock 100000000 2112 31 = 1861997999 := upsilonUpperBlock_step b30 h2143
    have b32 : upsilonUpperBlock 100000000 2112 32 = 1861997999 := upsilonUpperBlock_step b31 h2144
    exact b32
  ·
    have h2145 : upsilonUpperTerm 100000000 2145 = 420000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2146 : upsilonUpperTerm 100000000 2146 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2147 : upsilonUpperTerm 100000000 2147 = 113095239 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2148 : upsilonUpperTerm 100000000 2148 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2149 : upsilonUpperTerm 100000000 2149 = 134204794 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2150 : upsilonUpperTerm 100000000 2150 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2151 : upsilonUpperTerm 100000000 2151 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2152 : upsilonUpperTerm 100000000 2152 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2153 : upsilonUpperTerm 100000000 2153 = 100092937 := by
      rw [upsilonUpperTerm_of_factors _ _ [2153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2154 : upsilonUpperTerm 100000000 2154 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2155 : upsilonUpperTerm 100000000 2155 = 150697675 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2156 : upsilonUpperTerm 100000000 2156 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2157 : upsilonUpperTerm 100000000 2157 = 200557104 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2158 : upsilonUpperTerm 100000000 2158 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2159 : upsilonUpperTerm 100000000 2159 = 114285715 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2160 : upsilonUpperTerm 100000000 2160 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2161 : upsilonUpperTerm 100000000 2161 = 100092593 := by
      rw [upsilonUpperTerm_of_factors _ _ [2161] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2162 : upsilonUpperTerm 100000000 2162 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2163 : upsilonUpperTerm 100000000 2163 = 271895425 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2164 : upsilonUpperTerm 100000000 2164 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2165 : upsilonUpperTerm 100000000 2165 = 150694445 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2166 : upsilonUpperTerm 100000000 2166 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2167 : upsilonUpperTerm 100000000 2167 = 121224490 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2168 : upsilonUpperTerm 100000000 2168 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2169 : upsilonUpperTerm 100000000 2169 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2170 : upsilonUpperTerm 100000000 2170 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2144 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2144 1 = 420000001 := upsilonUpperBlock_step b0 h2145
    have b2 : upsilonUpperBlock 100000000 2144 2 = 420000001 := upsilonUpperBlock_step b1 h2146
    have b3 : upsilonUpperBlock 100000000 2144 3 = 533095240 := upsilonUpperBlock_step b2 h2147
    have b4 : upsilonUpperBlock 100000000 2144 4 = 533095240 := upsilonUpperBlock_step b3 h2148
    have b5 : upsilonUpperBlock 100000000 2144 5 = 667300034 := upsilonUpperBlock_step b4 h2149
    have b6 : upsilonUpperBlock 100000000 2144 6 = 667300034 := upsilonUpperBlock_step b5 h2150
    have b7 : upsilonUpperBlock 100000000 2144 7 = 667300034 := upsilonUpperBlock_step b6 h2151
    have b8 : upsilonUpperBlock 100000000 2144 8 = 667300034 := upsilonUpperBlock_step b7 h2152
    have b9 : upsilonUpperBlock 100000000 2144 9 = 767392971 := upsilonUpperBlock_step b8 h2153
    have b10 : upsilonUpperBlock 100000000 2144 10 = 767392971 := upsilonUpperBlock_step b9 h2154
    have b11 : upsilonUpperBlock 100000000 2144 11 = 918090646 := upsilonUpperBlock_step b10 h2155
    have b12 : upsilonUpperBlock 100000000 2144 12 = 918090646 := upsilonUpperBlock_step b11 h2156
    have b13 : upsilonUpperBlock 100000000 2144 13 = 1118647750 := upsilonUpperBlock_step b12 h2157
    have b14 : upsilonUpperBlock 100000000 2144 14 = 1118647750 := upsilonUpperBlock_step b13 h2158
    have b15 : upsilonUpperBlock 100000000 2144 15 = 1232933465 := upsilonUpperBlock_step b14 h2159
    have b16 : upsilonUpperBlock 100000000 2144 16 = 1232933465 := upsilonUpperBlock_step b15 h2160
    have b17 : upsilonUpperBlock 100000000 2144 17 = 1333026058 := upsilonUpperBlock_step b16 h2161
    have b18 : upsilonUpperBlock 100000000 2144 18 = 1333026058 := upsilonUpperBlock_step b17 h2162
    have b19 : upsilonUpperBlock 100000000 2144 19 = 1604921483 := upsilonUpperBlock_step b18 h2163
    have b20 : upsilonUpperBlock 100000000 2144 20 = 1604921483 := upsilonUpperBlock_step b19 h2164
    have b21 : upsilonUpperBlock 100000000 2144 21 = 1755615928 := upsilonUpperBlock_step b20 h2165
    have b22 : upsilonUpperBlock 100000000 2144 22 = 1755615928 := upsilonUpperBlock_step b21 h2166
    have b23 : upsilonUpperBlock 100000000 2144 23 = 1876840418 := upsilonUpperBlock_step b22 h2167
    have b24 : upsilonUpperBlock 100000000 2144 24 = 1876840418 := upsilonUpperBlock_step b23 h2168
    have b25 : upsilonUpperBlock 100000000 2144 25 = 1876840418 := upsilonUpperBlock_step b24 h2169
    have b26 : upsilonUpperBlock 100000000 2144 26 = 1876840418 := upsilonUpperBlock_step b25 h2170
    exact b26
  ·
    have h2171 : upsilonUpperTerm 100000000 2171 = 118072290 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2172 : upsilonUpperTerm 100000000 2172 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2173 : upsilonUpperTerm 100000000 2173 = 109038462 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2174 : upsilonUpperTerm 100000000 2174 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2175 : upsilonUpperTerm 100000000 2175 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2176 : upsilonUpperTerm 100000000 2176 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2170 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2170 1 = 118072290 := upsilonUpperBlock_step b0 h2171
    have b2 : upsilonUpperBlock 100000000 2170 2 = 118072290 := upsilonUpperBlock_step b1 h2172
    have b3 : upsilonUpperBlock 100000000 2170 3 = 227110752 := upsilonUpperBlock_step b2 h2173
    have b4 : upsilonUpperBlock 100000000 2170 4 = 227110752 := upsilonUpperBlock_step b3 h2174
    have b5 : upsilonUpperBlock 100000000 2170 5 = 227110752 := upsilonUpperBlock_step b4 h2175
    have b6 : upsilonUpperBlock 100000000 2170 6 = 227110752 := upsilonUpperBlock_step b5 h2176
    exact b6
  ·
    have h2177 : upsilonUpperTerm 100000000 2177 = 134193549 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2178 : upsilonUpperTerm 100000000 2178 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2179 : upsilonUpperTerm 100000000 2179 = 100091828 := by
      rw [upsilonUpperTerm_of_factors _ _ [2179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2180 : upsilonUpperTerm 100000000 2180 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2181 : upsilonUpperTerm 100000000 2181 = 200550965 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2182 : upsilonUpperTerm 100000000 2182 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2183 : upsilonUpperTerm 100000000 2183 = 109195403 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2184 : upsilonUpperTerm 100000000 2184 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2185 : upsilonUpperTerm 100000000 2185 = 181818182 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2186 : upsilonUpperTerm 100000000 2186 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2187 : upsilonUpperTerm 100000000 2187 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2188 : upsilonUpperTerm 100000000 2188 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2189 : upsilonUpperTerm 100000000 2189 = 121212122 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2190 : upsilonUpperTerm 100000000 2190 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2191 : upsilonUpperTerm 100000000 2191 = 134188035 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2192 : upsilonUpperTerm 100000000 2192 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2193 : upsilonUpperTerm 100000000 2193 = 235714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2194 : upsilonUpperTerm 100000000 2194 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2195 : upsilonUpperTerm 100000000 2195 = 150684932 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2196 : upsilonUpperTerm 100000000 2196 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2197 : upsilonUpperTerm 100000000 2197 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2198 : upsilonUpperTerm 100000000 2198 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2199 : upsilonUpperTerm 100000000 2199 = 200546449 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2200 : upsilonUpperTerm 100000000 2200 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2201 : upsilonUpperTerm 100000000 2201 = 109714286 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2202 : upsilonUpperTerm 100000000 2202 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2203 : upsilonUpperTerm 100000000 2203 = 100090827 := by
      rw [upsilonUpperTerm_of_factors _ _ [2203] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2204 : upsilonUpperTerm 100000000 2204 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2205 : upsilonUpperTerm 100000000 2205 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2206 : upsilonUpperTerm 100000000 2206 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2207 : upsilonUpperTerm 100000000 2207 = 100090662 := by
      rw [upsilonUpperTerm_of_factors _ _ [2207] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2208 : upsilonUpperTerm 100000000 2208 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2176 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2176 1 = 134193549 := upsilonUpperBlock_step b0 h2177
    have b2 : upsilonUpperBlock 100000000 2176 2 = 134193549 := upsilonUpperBlock_step b1 h2178
    have b3 : upsilonUpperBlock 100000000 2176 3 = 234285377 := upsilonUpperBlock_step b2 h2179
    have b4 : upsilonUpperBlock 100000000 2176 4 = 234285377 := upsilonUpperBlock_step b3 h2180
    have b5 : upsilonUpperBlock 100000000 2176 5 = 434836342 := upsilonUpperBlock_step b4 h2181
    have b6 : upsilonUpperBlock 100000000 2176 6 = 434836342 := upsilonUpperBlock_step b5 h2182
    have b7 : upsilonUpperBlock 100000000 2176 7 = 544031745 := upsilonUpperBlock_step b6 h2183
    have b8 : upsilonUpperBlock 100000000 2176 8 = 544031745 := upsilonUpperBlock_step b7 h2184
    have b9 : upsilonUpperBlock 100000000 2176 9 = 725849927 := upsilonUpperBlock_step b8 h2185
    have b10 : upsilonUpperBlock 100000000 2176 10 = 725849927 := upsilonUpperBlock_step b9 h2186
    have b11 : upsilonUpperBlock 100000000 2176 11 = 725849927 := upsilonUpperBlock_step b10 h2187
    have b12 : upsilonUpperBlock 100000000 2176 12 = 725849927 := upsilonUpperBlock_step b11 h2188
    have b13 : upsilonUpperBlock 100000000 2176 13 = 847062049 := upsilonUpperBlock_step b12 h2189
    have b14 : upsilonUpperBlock 100000000 2176 14 = 847062049 := upsilonUpperBlock_step b13 h2190
    have b15 : upsilonUpperBlock 100000000 2176 15 = 981250084 := upsilonUpperBlock_step b14 h2191
    have b16 : upsilonUpperBlock 100000000 2176 16 = 981250084 := upsilonUpperBlock_step b15 h2192
    have b17 : upsilonUpperBlock 100000000 2176 17 = 1216964370 := upsilonUpperBlock_step b16 h2193
    have b18 : upsilonUpperBlock 100000000 2176 18 = 1216964370 := upsilonUpperBlock_step b17 h2194
    have b19 : upsilonUpperBlock 100000000 2176 19 = 1367649302 := upsilonUpperBlock_step b18 h2195
    have b20 : upsilonUpperBlock 100000000 2176 20 = 1367649302 := upsilonUpperBlock_step b19 h2196
    have b21 : upsilonUpperBlock 100000000 2176 21 = 1367649302 := upsilonUpperBlock_step b20 h2197
    have b22 : upsilonUpperBlock 100000000 2176 22 = 1367649302 := upsilonUpperBlock_step b21 h2198
    have b23 : upsilonUpperBlock 100000000 2176 23 = 1568195751 := upsilonUpperBlock_step b22 h2199
    have b24 : upsilonUpperBlock 100000000 2176 24 = 1568195751 := upsilonUpperBlock_step b23 h2200
    have b25 : upsilonUpperBlock 100000000 2176 25 = 1677910037 := upsilonUpperBlock_step b24 h2201
    have b26 : upsilonUpperBlock 100000000 2176 26 = 1677910037 := upsilonUpperBlock_step b25 h2202
    have b27 : upsilonUpperBlock 100000000 2176 27 = 1778000864 := upsilonUpperBlock_step b26 h2203
    have b28 : upsilonUpperBlock 100000000 2176 28 = 1778000864 := upsilonUpperBlock_step b27 h2204
    have b29 : upsilonUpperBlock 100000000 2176 29 = 1778000864 := upsilonUpperBlock_step b28 h2205
    have b30 : upsilonUpperBlock 100000000 2176 30 = 1778000864 := upsilonUpperBlock_step b29 h2206
    have b31 : upsilonUpperBlock 100000000 2176 31 = 1878091526 := upsilonUpperBlock_step b30 h2207
    have b32 : upsilonUpperBlock 100000000 2176 32 = 1878091526 := upsilonUpperBlock_step b31 h2208
    exact b32
  ·
    have h2209 : upsilonUpperTerm 100000000 2209 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2210 : upsilonUpperTerm 100000000 2210 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2211 : upsilonUpperTerm 100000000 2211 = 247272728 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2212 : upsilonUpperTerm 100000000 2212 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2213 : upsilonUpperTerm 100000000 2213 = 100090416 := by
      rw [upsilonUpperTerm_of_factors _ _ [2213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2214 : upsilonUpperTerm 100000000 2214 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2215 : upsilonUpperTerm 100000000 2215 = 150678734 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2216 : upsilonUpperTerm 100000000 2216 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2217 : upsilonUpperTerm 100000000 2217 = 200542006 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2218 : upsilonUpperTerm 100000000 2218 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2219 : upsilonUpperTerm 100000000 2219 = 134177216 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2220 : upsilonUpperTerm 100000000 2220 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2221 : upsilonUpperTerm 100000000 2221 = 100090091 := by
      rw [upsilonUpperTerm_of_factors _ _ [2221] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2222 : upsilonUpperTerm 100000000 2222 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2223 : upsilonUpperTerm 100000000 2223 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2224 : upsilonUpperTerm 100000000 2224 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2225 : upsilonUpperTerm 100000000 2225 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2226 : upsilonUpperTerm 100000000 2226 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2227 : upsilonUpperTerm 100000000 2227 = 114230770 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2228 : upsilonUpperTerm 100000000 2228 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2229 : upsilonUpperTerm 100000000 2229 = 200539084 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2230 : upsilonUpperTerm 100000000 2230 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2231 : upsilonUpperTerm 100000000 2231 = 111363637 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2232 : upsilonUpperTerm 100000000 2232 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2233 : upsilonUpperTerm 100000000 2233 = 171428572 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2234 : upsilonUpperTerm 100000000 2234 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2235 : upsilonUpperTerm 100000000 2235 = 304054055 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2236 : upsilonUpperTerm 100000000 2236 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2237 : upsilonUpperTerm 100000000 2237 = 100089446 := by
      rw [upsilonUpperTerm_of_factors _ _ [2237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2238 : upsilonUpperTerm 100000000 2238 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2239 : upsilonUpperTerm 100000000 2239 = 100089366 := by
      rw [upsilonUpperTerm_of_factors _ _ [2239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2240 : upsilonUpperTerm 100000000 2240 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2208 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2208 1 = 0 := upsilonUpperBlock_step b0 h2209
    have b2 : upsilonUpperBlock 100000000 2208 2 = 0 := upsilonUpperBlock_step b1 h2210
    have b3 : upsilonUpperBlock 100000000 2208 3 = 247272728 := upsilonUpperBlock_step b2 h2211
    have b4 : upsilonUpperBlock 100000000 2208 4 = 247272728 := upsilonUpperBlock_step b3 h2212
    have b5 : upsilonUpperBlock 100000000 2208 5 = 347363144 := upsilonUpperBlock_step b4 h2213
    have b6 : upsilonUpperBlock 100000000 2208 6 = 347363144 := upsilonUpperBlock_step b5 h2214
    have b7 : upsilonUpperBlock 100000000 2208 7 = 498041878 := upsilonUpperBlock_step b6 h2215
    have b8 : upsilonUpperBlock 100000000 2208 8 = 498041878 := upsilonUpperBlock_step b7 h2216
    have b9 : upsilonUpperBlock 100000000 2208 9 = 698583884 := upsilonUpperBlock_step b8 h2217
    have b10 : upsilonUpperBlock 100000000 2208 10 = 698583884 := upsilonUpperBlock_step b9 h2218
    have b11 : upsilonUpperBlock 100000000 2208 11 = 832761100 := upsilonUpperBlock_step b10 h2219
    have b12 : upsilonUpperBlock 100000000 2208 12 = 832761100 := upsilonUpperBlock_step b11 h2220
    have b13 : upsilonUpperBlock 100000000 2208 13 = 932851191 := upsilonUpperBlock_step b12 h2221
    have b14 : upsilonUpperBlock 100000000 2208 14 = 932851191 := upsilonUpperBlock_step b13 h2222
    have b15 : upsilonUpperBlock 100000000 2208 15 = 932851191 := upsilonUpperBlock_step b14 h2223
    have b16 : upsilonUpperBlock 100000000 2208 16 = 932851191 := upsilonUpperBlock_step b15 h2224
    have b17 : upsilonUpperBlock 100000000 2208 17 = 932851191 := upsilonUpperBlock_step b16 h2225
    have b18 : upsilonUpperBlock 100000000 2208 18 = 932851191 := upsilonUpperBlock_step b17 h2226
    have b19 : upsilonUpperBlock 100000000 2208 19 = 1047081961 := upsilonUpperBlock_step b18 h2227
    have b20 : upsilonUpperBlock 100000000 2208 20 = 1047081961 := upsilonUpperBlock_step b19 h2228
    have b21 : upsilonUpperBlock 100000000 2208 21 = 1247621045 := upsilonUpperBlock_step b20 h2229
    have b22 : upsilonUpperBlock 100000000 2208 22 = 1247621045 := upsilonUpperBlock_step b21 h2230
    have b23 : upsilonUpperBlock 100000000 2208 23 = 1358984682 := upsilonUpperBlock_step b22 h2231
    have b24 : upsilonUpperBlock 100000000 2208 24 = 1358984682 := upsilonUpperBlock_step b23 h2232
    have b25 : upsilonUpperBlock 100000000 2208 25 = 1530413254 := upsilonUpperBlock_step b24 h2233
    have b26 : upsilonUpperBlock 100000000 2208 26 = 1530413254 := upsilonUpperBlock_step b25 h2234
    have b27 : upsilonUpperBlock 100000000 2208 27 = 1834467309 := upsilonUpperBlock_step b26 h2235
    have b28 : upsilonUpperBlock 100000000 2208 28 = 1834467309 := upsilonUpperBlock_step b27 h2236
    have b29 : upsilonUpperBlock 100000000 2208 29 = 1934556755 := upsilonUpperBlock_step b28 h2237
    have b30 : upsilonUpperBlock 100000000 2208 30 = 1934556755 := upsilonUpperBlock_step b29 h2238
    have b31 : upsilonUpperBlock 100000000 2208 31 = 2034646121 := upsilonUpperBlock_step b30 h2239
    have b32 : upsilonUpperBlock 100000000 2208 32 = 2034646121 := upsilonUpperBlock_step b31 h2240
    exact b32
  ·
    have h2241 : upsilonUpperTerm 100000000 2241 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2242 : upsilonUpperTerm 100000000 2242 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2243 : upsilonUpperTerm 100000000 2243 = 100089207 := by
      rw [upsilonUpperTerm_of_factors _ _ [2243] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2244 : upsilonUpperTerm 100000000 2244 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2245 : upsilonUpperTerm 100000000 2245 = 150669643 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2246 : upsilonUpperTerm 100000000 2246 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2247 : upsilonUpperTerm 100000000 2247 = 271698114 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2248 : upsilonUpperTerm 100000000 2248 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2249 : upsilonUpperTerm 100000000 2249 = 118023256 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2250 : upsilonUpperTerm 100000000 2250 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2251 : upsilonUpperTerm 100000000 2251 = 100088889 := by
      rw [upsilonUpperTerm_of_factors _ _ [2251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2252 : upsilonUpperTerm 100000000 2252 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2253 : upsilonUpperTerm 100000000 2253 = 200533334 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,751] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2254 : upsilonUpperTerm 100000000 2254 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2255 : upsilonUpperTerm 100000000 2255 = 189000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2256 : upsilonUpperTerm 100000000 2256 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2257 : upsilonUpperTerm 100000000 2257 = 109074075 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2258 : upsilonUpperTerm 100000000 2258 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2259 : upsilonUpperTerm 100000000 2259 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2260 : upsilonUpperTerm 100000000 2260 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2261 : upsilonUpperTerm 100000000 2261 = 166666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2262 : upsilonUpperTerm 100000000 2262 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2263 : upsilonUpperTerm 100000000 2263 = 109629630 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2264 : upsilonUpperTerm 100000000 2264 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2265 : upsilonUpperTerm 100000000 2265 = 304000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2266 : upsilonUpperTerm 100000000 2266 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2267 : upsilonUpperTerm 100000000 2267 = 100088262 := by
      rw [upsilonUpperTerm_of_factors _ _ [2267] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2268 : upsilonUpperTerm 100000000 2268 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2269 : upsilonUpperTerm 100000000 2269 = 100088184 := by
      rw [upsilonUpperTerm_of_factors _ _ [2269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2270 : upsilonUpperTerm 100000000 2270 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2271 : upsilonUpperTerm 100000000 2271 = 200529101 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,757] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2272 : upsilonUpperTerm 100000000 2272 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2240 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2240 1 = 0 := upsilonUpperBlock_step b0 h2241
    have b2 : upsilonUpperBlock 100000000 2240 2 = 0 := upsilonUpperBlock_step b1 h2242
    have b3 : upsilonUpperBlock 100000000 2240 3 = 100089207 := upsilonUpperBlock_step b2 h2243
    have b4 : upsilonUpperBlock 100000000 2240 4 = 100089207 := upsilonUpperBlock_step b3 h2244
    have b5 : upsilonUpperBlock 100000000 2240 5 = 250758850 := upsilonUpperBlock_step b4 h2245
    have b6 : upsilonUpperBlock 100000000 2240 6 = 250758850 := upsilonUpperBlock_step b5 h2246
    have b7 : upsilonUpperBlock 100000000 2240 7 = 522456964 := upsilonUpperBlock_step b6 h2247
    have b8 : upsilonUpperBlock 100000000 2240 8 = 522456964 := upsilonUpperBlock_step b7 h2248
    have b9 : upsilonUpperBlock 100000000 2240 9 = 640480220 := upsilonUpperBlock_step b8 h2249
    have b10 : upsilonUpperBlock 100000000 2240 10 = 640480220 := upsilonUpperBlock_step b9 h2250
    have b11 : upsilonUpperBlock 100000000 2240 11 = 740569109 := upsilonUpperBlock_step b10 h2251
    have b12 : upsilonUpperBlock 100000000 2240 12 = 740569109 := upsilonUpperBlock_step b11 h2252
    have b13 : upsilonUpperBlock 100000000 2240 13 = 941102443 := upsilonUpperBlock_step b12 h2253
    have b14 : upsilonUpperBlock 100000000 2240 14 = 941102443 := upsilonUpperBlock_step b13 h2254
    have b15 : upsilonUpperBlock 100000000 2240 15 = 1130102444 := upsilonUpperBlock_step b14 h2255
    have b16 : upsilonUpperBlock 100000000 2240 16 = 1130102444 := upsilonUpperBlock_step b15 h2256
    have b17 : upsilonUpperBlock 100000000 2240 17 = 1239176519 := upsilonUpperBlock_step b16 h2257
    have b18 : upsilonUpperBlock 100000000 2240 18 = 1239176519 := upsilonUpperBlock_step b17 h2258
    have b19 : upsilonUpperBlock 100000000 2240 19 = 1239176519 := upsilonUpperBlock_step b18 h2259
    have b20 : upsilonUpperBlock 100000000 2240 20 = 1239176519 := upsilonUpperBlock_step b19 h2260
    have b21 : upsilonUpperBlock 100000000 2240 21 = 1405843186 := upsilonUpperBlock_step b20 h2261
    have b22 : upsilonUpperBlock 100000000 2240 22 = 1405843186 := upsilonUpperBlock_step b21 h2262
    have b23 : upsilonUpperBlock 100000000 2240 23 = 1515472816 := upsilonUpperBlock_step b22 h2263
    have b24 : upsilonUpperBlock 100000000 2240 24 = 1515472816 := upsilonUpperBlock_step b23 h2264
    have b25 : upsilonUpperBlock 100000000 2240 25 = 1819472817 := upsilonUpperBlock_step b24 h2265
    have b26 : upsilonUpperBlock 100000000 2240 26 = 1819472817 := upsilonUpperBlock_step b25 h2266
    have b27 : upsilonUpperBlock 100000000 2240 27 = 1919561079 := upsilonUpperBlock_step b26 h2267
    have b28 : upsilonUpperBlock 100000000 2240 28 = 1919561079 := upsilonUpperBlock_step b27 h2268
    have b29 : upsilonUpperBlock 100000000 2240 29 = 2019649263 := upsilonUpperBlock_step b28 h2269
    have b30 : upsilonUpperBlock 100000000 2240 30 = 2019649263 := upsilonUpperBlock_step b29 h2270
    have b31 : upsilonUpperBlock 100000000 2240 31 = 2220178364 := upsilonUpperBlock_step b30 h2271
    have b32 : upsilonUpperBlock 100000000 2240 32 = 2220178364 := upsilonUpperBlock_step b31 h2272
    exact b32
  ·
    have h2273 : upsilonUpperTerm 100000000 2273 = 100088029 := by
      rw [upsilonUpperTerm_of_factors _ _ [2273] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2274 : upsilonUpperTerm 100000000 2274 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2275 : upsilonUpperTerm 100000000 2275 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2276 : upsilonUpperTerm 100000000 2276 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2277 : upsilonUpperTerm 100000000 2277 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2278 : upsilonUpperTerm 100000000 2278 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2279 : upsilonUpperTerm 100000000 2279 = 108791209 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2280 : upsilonUpperTerm 100000000 2280 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2281 : upsilonUpperTerm 100000000 2281 = 100087720 := by
      rw [upsilonUpperTerm_of_factors _ _ [2281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2282 : upsilonUpperTerm 100000000 2282 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2283 : upsilonUpperTerm 100000000 2283 = 200526316 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,761] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2284 : upsilonUpperTerm 100000000 2284 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2285 : upsilonUpperTerm 100000000 2285 = 150657895 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2286 : upsilonUpperTerm 100000000 2286 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2287 : upsilonUpperTerm 100000000 2287 = 100087490 := by
      rw [upsilonUpperTerm_of_factors _ _ [2287] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2288 : upsilonUpperTerm 100000000 2288 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2289 : upsilonUpperTerm 100000000 2289 = 271604939 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2290 : upsilonUpperTerm 100000000 2290 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2291 : upsilonUpperTerm 100000000 2291 = 109890110 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2292 : upsilonUpperTerm 100000000 2292 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2293 : upsilonUpperTerm 100000000 2293 = 100087261 := by
      rw [upsilonUpperTerm_of_factors _ _ [2293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2294 : upsilonUpperTerm 100000000 2294 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2295 : upsilonUpperTerm 100000000 2295 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2296 : upsilonUpperTerm 100000000 2296 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2297 : upsilonUpperTerm 100000000 2297 = 100087109 := by
      rw [upsilonUpperTerm_of_factors _ _ [2297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2298 : upsilonUpperTerm 100000000 2298 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2299 : upsilonUpperTerm 100000000 2299 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2300 : upsilonUpperTerm 100000000 2300 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2301 : upsilonUpperTerm 100000000 2301 = 241379311 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2302 : upsilonUpperTerm 100000000 2302 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2303 : upsilonUpperTerm 100000000 2303 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2304 : upsilonUpperTerm 100000000 2304 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 2272 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 2272 1 = 100088029 := upsilonUpperBlock_step b0 h2273
    have b2 : upsilonUpperBlock 100000000 2272 2 = 100088029 := upsilonUpperBlock_step b1 h2274
    have b3 : upsilonUpperBlock 100000000 2272 3 = 100088029 := upsilonUpperBlock_step b2 h2275
    have b4 : upsilonUpperBlock 100000000 2272 4 = 100088029 := upsilonUpperBlock_step b3 h2276
    have b5 : upsilonUpperBlock 100000000 2272 5 = 100088029 := upsilonUpperBlock_step b4 h2277
    have b6 : upsilonUpperBlock 100000000 2272 6 = 100088029 := upsilonUpperBlock_step b5 h2278
    have b7 : upsilonUpperBlock 100000000 2272 7 = 208879238 := upsilonUpperBlock_step b6 h2279
    have b8 : upsilonUpperBlock 100000000 2272 8 = 208879238 := upsilonUpperBlock_step b7 h2280
    have b9 : upsilonUpperBlock 100000000 2272 9 = 308966958 := upsilonUpperBlock_step b8 h2281
    have b10 : upsilonUpperBlock 100000000 2272 10 = 308966958 := upsilonUpperBlock_step b9 h2282
    have b11 : upsilonUpperBlock 100000000 2272 11 = 509493274 := upsilonUpperBlock_step b10 h2283
    have b12 : upsilonUpperBlock 100000000 2272 12 = 509493274 := upsilonUpperBlock_step b11 h2284
    have b13 : upsilonUpperBlock 100000000 2272 13 = 660151169 := upsilonUpperBlock_step b12 h2285
    have b14 : upsilonUpperBlock 100000000 2272 14 = 660151169 := upsilonUpperBlock_step b13 h2286
    have b15 : upsilonUpperBlock 100000000 2272 15 = 760238659 := upsilonUpperBlock_step b14 h2287
    have b16 : upsilonUpperBlock 100000000 2272 16 = 760238659 := upsilonUpperBlock_step b15 h2288
    have b17 : upsilonUpperBlock 100000000 2272 17 = 1031843598 := upsilonUpperBlock_step b16 h2289
    have b18 : upsilonUpperBlock 100000000 2272 18 = 1031843598 := upsilonUpperBlock_step b17 h2290
    have b19 : upsilonUpperBlock 100000000 2272 19 = 1141733708 := upsilonUpperBlock_step b18 h2291
    have b20 : upsilonUpperBlock 100000000 2272 20 = 1141733708 := upsilonUpperBlock_step b19 h2292
    have b21 : upsilonUpperBlock 100000000 2272 21 = 1241820969 := upsilonUpperBlock_step b20 h2293
    have b22 : upsilonUpperBlock 100000000 2272 22 = 1241820969 := upsilonUpperBlock_step b21 h2294
    have b23 : upsilonUpperBlock 100000000 2272 23 = 1241820969 := upsilonUpperBlock_step b22 h2295
    have b24 : upsilonUpperBlock 100000000 2272 24 = 1241820969 := upsilonUpperBlock_step b23 h2296
    have b25 : upsilonUpperBlock 100000000 2272 25 = 1341908078 := upsilonUpperBlock_step b24 h2297
    have b26 : upsilonUpperBlock 100000000 2272 26 = 1341908078 := upsilonUpperBlock_step b25 h2298
    have b27 : upsilonUpperBlock 100000000 2272 27 = 1341908078 := upsilonUpperBlock_step b26 h2299
    have b28 : upsilonUpperBlock 100000000 2272 28 = 1341908078 := upsilonUpperBlock_step b27 h2300
    have b29 : upsilonUpperBlock 100000000 2272 29 = 1583287389 := upsilonUpperBlock_step b28 h2301
    have b30 : upsilonUpperBlock 100000000 2272 30 = 1583287389 := upsilonUpperBlock_step b29 h2302
    have b31 : upsilonUpperBlock 100000000 2272 31 = 1583287389 := upsilonUpperBlock_step b30 h2303
    have b32 : upsilonUpperBlock 100000000 2272 32 = 1583287389 := upsilonUpperBlock_step b31 h2304
    exact b32

end Subcubic.UpsilonFinite
