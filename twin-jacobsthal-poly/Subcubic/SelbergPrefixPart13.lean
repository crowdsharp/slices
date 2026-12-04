import Subcubic.SelbergPrefixPart11

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_13 :
    selbergScaledBlock 100000000 2048 32 = 745279 ∧
    selbergScaledBlock 100000000 2080 32 = 839378 ∧
    selbergScaledBlock 100000000 2112 32 = 733798 ∧
    selbergScaledBlock 100000000 2144 32 = 767243 ∧
    selbergScaledBlock 100000000 2176 32 = 721641 ∧
    selbergScaledBlock 100000000 2208 32 = 739257 ∧
    selbergScaledBlock 100000000 2240 32 = 789234 ∧
    selbergScaledBlock 100000000 2272 32 = 579987 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2049 : selbergScaledTerm 100000000 2049 = 73313 := by
      rw [selbergScaledTerm_of_factors _ _ [3,683] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2050 : selbergScaledTerm 100000000 2050 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2051 : selbergScaledTerm 100000000 2051 = 57077 := by
      rw [selbergScaledTerm_of_factors _ _ [7,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2052 : selbergScaledTerm 100000000 2052 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2053 : selbergScaledTerm 100000000 2053 = 48732 := by
      rw [selbergScaledTerm_of_factors _ _ [2053] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2054 : selbergScaledTerm 100000000 2054 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2055 : selbergScaledTerm 100000000 2055 = 91911 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2056 : selbergScaledTerm 100000000 2056 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2057 : selbergScaledTerm 100000000 2057 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2058 : selbergScaledTerm 100000000 2058 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2059 : selbergScaledTerm 100000000 2059 = 51020 := by
      rw [selbergScaledTerm_of_factors _ _ [29,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2060 : selbergScaledTerm 100000000 2060 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2061 : selbergScaledTerm 100000000 2061 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2062 : selbergScaledTerm 100000000 2062 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2063 : selbergScaledTerm 100000000 2063 = 48496 := by
      rw [selbergScaledTerm_of_factors _ _ [2063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2064 : selbergScaledTerm 100000000 2064 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2065 : selbergScaledTerm 100000000 2065 = 71839 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2066 : selbergScaledTerm 100000000 2066 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2067 : selbergScaledTerm 100000000 2067 = 80128 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2068 : selbergScaledTerm 100000000 2068 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2069 : selbergScaledTerm 100000000 2069 = 48355 := by
      rw [selbergScaledTerm_of_factors _ _ [2069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2070 : selbergScaledTerm 100000000 2070 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2071 : selbergScaledTerm 100000000 2071 = 51440 := by
      rw [selbergScaledTerm_of_factors _ _ [19,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2072 : selbergScaledTerm 100000000 2072 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2073 : selbergScaledTerm 100000000 2073 = 72463 := by
      rw [selbergScaledTerm_of_factors _ _ [3,691] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2074 : selbergScaledTerm 100000000 2074 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2075 : selbergScaledTerm 100000000 2075 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2076 : selbergScaledTerm 100000000 2076 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2077 : selbergScaledTerm 100000000 2077 = 50505 := by
      rw [selbergScaledTerm_of_factors _ _ [31,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2078 : selbergScaledTerm 100000000 2078 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2079 : selbergScaledTerm 100000000 2079 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,7,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2080 : selbergScaledTerm 100000000 2080 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2048 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2048 1 = 73313 := selbergScaledBlock_step b0 h2049
    have b2 : selbergScaledBlock 100000000 2048 2 = 73313 := selbergScaledBlock_step b1 h2050
    have b3 : selbergScaledBlock 100000000 2048 3 = 130390 := selbergScaledBlock_step b2 h2051
    have b4 : selbergScaledBlock 100000000 2048 4 = 130390 := selbergScaledBlock_step b3 h2052
    have b5 : selbergScaledBlock 100000000 2048 5 = 179122 := selbergScaledBlock_step b4 h2053
    have b6 : selbergScaledBlock 100000000 2048 6 = 179122 := selbergScaledBlock_step b5 h2054
    have b7 : selbergScaledBlock 100000000 2048 7 = 271033 := selbergScaledBlock_step b6 h2055
    have b8 : selbergScaledBlock 100000000 2048 8 = 271033 := selbergScaledBlock_step b7 h2056
    have b9 : selbergScaledBlock 100000000 2048 9 = 271033 := selbergScaledBlock_step b8 h2057
    have b10 : selbergScaledBlock 100000000 2048 10 = 271033 := selbergScaledBlock_step b9 h2058
    have b11 : selbergScaledBlock 100000000 2048 11 = 322053 := selbergScaledBlock_step b10 h2059
    have b12 : selbergScaledBlock 100000000 2048 12 = 322053 := selbergScaledBlock_step b11 h2060
    have b13 : selbergScaledBlock 100000000 2048 13 = 322053 := selbergScaledBlock_step b12 h2061
    have b14 : selbergScaledBlock 100000000 2048 14 = 322053 := selbergScaledBlock_step b13 h2062
    have b15 : selbergScaledBlock 100000000 2048 15 = 370549 := selbergScaledBlock_step b14 h2063
    have b16 : selbergScaledBlock 100000000 2048 16 = 370549 := selbergScaledBlock_step b15 h2064
    have b17 : selbergScaledBlock 100000000 2048 17 = 442388 := selbergScaledBlock_step b16 h2065
    have b18 : selbergScaledBlock 100000000 2048 18 = 442388 := selbergScaledBlock_step b17 h2066
    have b19 : selbergScaledBlock 100000000 2048 19 = 522516 := selbergScaledBlock_step b18 h2067
    have b20 : selbergScaledBlock 100000000 2048 20 = 522516 := selbergScaledBlock_step b19 h2068
    have b21 : selbergScaledBlock 100000000 2048 21 = 570871 := selbergScaledBlock_step b20 h2069
    have b22 : selbergScaledBlock 100000000 2048 22 = 570871 := selbergScaledBlock_step b21 h2070
    have b23 : selbergScaledBlock 100000000 2048 23 = 622311 := selbergScaledBlock_step b22 h2071
    have b24 : selbergScaledBlock 100000000 2048 24 = 622311 := selbergScaledBlock_step b23 h2072
    have b25 : selbergScaledBlock 100000000 2048 25 = 694774 := selbergScaledBlock_step b24 h2073
    have b26 : selbergScaledBlock 100000000 2048 26 = 694774 := selbergScaledBlock_step b25 h2074
    have b27 : selbergScaledBlock 100000000 2048 27 = 694774 := selbergScaledBlock_step b26 h2075
    have b28 : selbergScaledBlock 100000000 2048 28 = 694774 := selbergScaledBlock_step b27 h2076
    have b29 : selbergScaledBlock 100000000 2048 29 = 745279 := selbergScaledBlock_step b28 h2077
    have b30 : selbergScaledBlock 100000000 2048 30 = 745279 := selbergScaledBlock_step b29 h2078
    have b31 : selbergScaledBlock 100000000 2048 31 = 745279 := selbergScaledBlock_step b30 h2079
    have b32 : selbergScaledBlock 100000000 2048 32 = 745279 := selbergScaledBlock_step b31 h2080
    exact b32
  ·
    have h2081 : selbergScaledTerm 100000000 2081 = 48076 := by
      rw [selbergScaledTerm_of_factors _ _ [2081] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2082 : selbergScaledTerm 100000000 2082 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2083 : selbergScaledTerm 100000000 2083 = 48030 := by
      rw [selbergScaledTerm_of_factors _ _ [2083] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2084 : selbergScaledTerm 100000000 2084 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2085 : selbergScaledTerm 100000000 2085 = 90579 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2086 : selbergScaledTerm 100000000 2086 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2087 : selbergScaledTerm 100000000 2087 = 47938 := by
      rw [selbergScaledTerm_of_factors _ _ [2087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2088 : selbergScaledTerm 100000000 2088 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2089 : selbergScaledTerm 100000000 2089 = 47892 := by
      rw [selbergScaledTerm_of_factors _ _ [2089] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2090 : selbergScaledTerm 100000000 2090 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2091 : selbergScaledTerm 100000000 2091 = 78125 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2092 : selbergScaledTerm 100000000 2092 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2093 : selbergScaledTerm 100000000 2093 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [7,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2094 : selbergScaledTerm 100000000 2094 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2095 : selbergScaledTerm 100000000 2095 = 59808 := by
      rw [selbergScaledTerm_of_factors _ _ [5,419] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2096 : selbergScaledTerm 100000000 2096 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2097 : selbergScaledTerm 100000000 2097 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,233] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2098 : selbergScaledTerm 100000000 2098 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2099 : selbergScaledTerm 100000000 2099 = 47664 := by
      rw [selbergScaledTerm_of_factors _ _ [2099] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2100 : selbergScaledTerm 100000000 2100 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2101 : selbergScaledTerm 100000000 2101 = 52631 := by
      rw [selbergScaledTerm_of_factors _ _ [11,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2102 : selbergScaledTerm 100000000 2102 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2103 : selbergScaledTerm 100000000 2103 = 71428 := by
      rw [selbergScaledTerm_of_factors _ _ [3,701] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2104 : selbergScaledTerm 100000000 2104 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2105 : selbergScaledTerm 100000000 2105 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [5,421] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2106 : selbergScaledTerm 100000000 2106 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2107 : selbergScaledTerm 100000000 2107 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2108 : selbergScaledTerm 100000000 2108 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2109 : selbergScaledTerm 100000000 2109 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [3,19,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2110 : selbergScaledTerm 100000000 2110 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2111 : selbergScaledTerm 100000000 2111 = 47393 := by
      rw [selbergScaledTerm_of_factors _ _ [2111] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2112 : selbergScaledTerm 100000000 2112 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2080 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2080 1 = 48076 := selbergScaledBlock_step b0 h2081
    have b2 : selbergScaledBlock 100000000 2080 2 = 48076 := selbergScaledBlock_step b1 h2082
    have b3 : selbergScaledBlock 100000000 2080 3 = 96106 := selbergScaledBlock_step b2 h2083
    have b4 : selbergScaledBlock 100000000 2080 4 = 96106 := selbergScaledBlock_step b3 h2084
    have b5 : selbergScaledBlock 100000000 2080 5 = 186685 := selbergScaledBlock_step b4 h2085
    have b6 : selbergScaledBlock 100000000 2080 6 = 186685 := selbergScaledBlock_step b5 h2086
    have b7 : selbergScaledBlock 100000000 2080 7 = 234623 := selbergScaledBlock_step b6 h2087
    have b8 : selbergScaledBlock 100000000 2080 8 = 234623 := selbergScaledBlock_step b7 h2088
    have b9 : selbergScaledBlock 100000000 2080 9 = 282515 := selbergScaledBlock_step b8 h2089
    have b10 : selbergScaledBlock 100000000 2080 10 = 282515 := selbergScaledBlock_step b9 h2090
    have b11 : selbergScaledBlock 100000000 2080 11 = 360640 := selbergScaledBlock_step b10 h2091
    have b12 : selbergScaledBlock 100000000 2080 12 = 360640 := selbergScaledBlock_step b11 h2092
    have b13 : selbergScaledBlock 100000000 2080 13 = 423771 := selbergScaledBlock_step b12 h2093
    have b14 : selbergScaledBlock 100000000 2080 14 = 423771 := selbergScaledBlock_step b13 h2094
    have b15 : selbergScaledBlock 100000000 2080 15 = 483579 := selbergScaledBlock_step b14 h2095
    have b16 : selbergScaledBlock 100000000 2080 16 = 483579 := selbergScaledBlock_step b15 h2096
    have b17 : selbergScaledBlock 100000000 2080 17 = 483579 := selbergScaledBlock_step b16 h2097
    have b18 : selbergScaledBlock 100000000 2080 18 = 483579 := selbergScaledBlock_step b17 h2098
    have b19 : selbergScaledBlock 100000000 2080 19 = 531243 := selbergScaledBlock_step b18 h2099
    have b20 : selbergScaledBlock 100000000 2080 20 = 531243 := selbergScaledBlock_step b19 h2100
    have b21 : selbergScaledBlock 100000000 2080 21 = 583874 := selbergScaledBlock_step b20 h2101
    have b22 : selbergScaledBlock 100000000 2080 22 = 583874 := selbergScaledBlock_step b21 h2102
    have b23 : selbergScaledBlock 100000000 2080 23 = 655302 := selbergScaledBlock_step b22 h2103
    have b24 : selbergScaledBlock 100000000 2080 24 = 655302 := selbergScaledBlock_step b23 h2104
    have b25 : selbergScaledBlock 100000000 2080 25 = 714825 := selbergScaledBlock_step b24 h2105
    have b26 : selbergScaledBlock 100000000 2080 26 = 714825 := selbergScaledBlock_step b25 h2106
    have b27 : selbergScaledBlock 100000000 2080 27 = 714825 := selbergScaledBlock_step b26 h2107
    have b28 : selbergScaledBlock 100000000 2080 28 = 714825 := selbergScaledBlock_step b27 h2108
    have b29 : selbergScaledBlock 100000000 2080 29 = 791985 := selbergScaledBlock_step b28 h2109
    have b30 : selbergScaledBlock 100000000 2080 30 = 791985 := selbergScaledBlock_step b29 h2110
    have b31 : selbergScaledBlock 100000000 2080 31 = 839378 := selbergScaledBlock_step b30 h2111
    have b32 : selbergScaledBlock 100000000 2080 32 = 839378 := selbergScaledBlock_step b31 h2112
    exact b32
  ·
    have h2113 : selbergScaledTerm 100000000 2113 = 47348 := by
      rw [selbergScaledTerm_of_factors _ _ [2113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2114 : selbergScaledTerm 100000000 2114 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2115 : selbergScaledTerm 100000000 2115 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2116 : selbergScaledTerm 100000000 2116 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2117 : selbergScaledTerm 100000000 2117 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [29,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2118 : selbergScaledTerm 100000000 2118 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2119 : selbergScaledTerm 100000000 2119 = 51440 := by
      rw [selbergScaledTerm_of_factors _ _ [13,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2120 : selbergScaledTerm 100000000 2120 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2121 : selbergScaledTerm 100000000 2121 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2122 : selbergScaledTerm 100000000 2122 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2123 : selbergScaledTerm 100000000 2123 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [11,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2124 : selbergScaledTerm 100000000 2124 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2125 : selbergScaledTerm 100000000 2125 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2126 : selbergScaledTerm 100000000 2126 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2127 : selbergScaledTerm 100000000 2127 = 70621 := by
      rw [selbergScaledTerm_of_factors _ _ [3,709] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2128 : selbergScaledTerm 100000000 2128 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2129 : selbergScaledTerm 100000000 2129 = 46992 := by
      rw [selbergScaledTerm_of_factors _ _ [2129] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2130 : selbergScaledTerm 100000000 2130 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2131 : selbergScaledTerm 100000000 2131 = 46948 := by
      rw [selbergScaledTerm_of_factors _ _ [2131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2132 : selbergScaledTerm 100000000 2132 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2133 : selbergScaledTerm 100000000 2133 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2134 : selbergScaledTerm 100000000 2134 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2135 : selbergScaledTerm 100000000 2135 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2136 : selbergScaledTerm 100000000 2136 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2137 : selbergScaledTerm 100000000 2137 = 46816 := by
      rw [selbergScaledTerm_of_factors _ _ [2137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2138 : selbergScaledTerm 100000000 2138 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2139 : selbergScaledTerm 100000000 2139 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [3,23,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2140 : selbergScaledTerm 100000000 2140 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2141 : selbergScaledTerm 100000000 2141 = 46728 := by
      rw [selbergScaledTerm_of_factors _ _ [2141] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2142 : selbergScaledTerm 100000000 2142 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2143 : selbergScaledTerm 100000000 2143 = 46685 := by
      rw [selbergScaledTerm_of_factors _ _ [2143] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2144 : selbergScaledTerm 100000000 2144 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2112 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2112 1 = 47348 := selbergScaledBlock_step b0 h2113
    have b2 : selbergScaledBlock 100000000 2112 2 = 47348 := selbergScaledBlock_step b1 h2114
    have b3 : selbergScaledBlock 100000000 2112 3 = 47348 := selbergScaledBlock_step b2 h2115
    have b4 : selbergScaledBlock 100000000 2112 4 = 47348 := selbergScaledBlock_step b3 h2116
    have b5 : selbergScaledBlock 100000000 2112 5 = 96951 := selbergScaledBlock_step b4 h2117
    have b6 : selbergScaledBlock 100000000 2112 6 = 96951 := selbergScaledBlock_step b5 h2118
    have b7 : selbergScaledBlock 100000000 2112 7 = 148391 := selbergScaledBlock_step b6 h2119
    have b8 : selbergScaledBlock 100000000 2112 8 = 148391 := selbergScaledBlock_step b7 h2120
    have b9 : selbergScaledBlock 100000000 2112 9 = 231724 := selbergScaledBlock_step b8 h2121
    have b10 : selbergScaledBlock 100000000 2112 10 = 231724 := selbergScaledBlock_step b9 h2122
    have b11 : selbergScaledBlock 100000000 2112 11 = 283807 := selbergScaledBlock_step b10 h2123
    have b12 : selbergScaledBlock 100000000 2112 12 = 283807 := selbergScaledBlock_step b11 h2124
    have b13 : selbergScaledBlock 100000000 2112 13 = 283807 := selbergScaledBlock_step b12 h2125
    have b14 : selbergScaledBlock 100000000 2112 14 = 283807 := selbergScaledBlock_step b13 h2126
    have b15 : selbergScaledBlock 100000000 2112 15 = 354428 := selbergScaledBlock_step b14 h2127
    have b16 : selbergScaledBlock 100000000 2112 16 = 354428 := selbergScaledBlock_step b15 h2128
    have b17 : selbergScaledBlock 100000000 2112 17 = 401420 := selbergScaledBlock_step b16 h2129
    have b18 : selbergScaledBlock 100000000 2112 18 = 401420 := selbergScaledBlock_step b17 h2130
    have b19 : selbergScaledBlock 100000000 2112 19 = 448368 := selbergScaledBlock_step b18 h2131
    have b20 : selbergScaledBlock 100000000 2112 20 = 448368 := selbergScaledBlock_step b19 h2132
    have b21 : selbergScaledBlock 100000000 2112 21 = 448368 := selbergScaledBlock_step b20 h2133
    have b22 : selbergScaledBlock 100000000 2112 22 = 448368 := selbergScaledBlock_step b21 h2134
    have b23 : selbergScaledBlock 100000000 2112 23 = 517812 := selbergScaledBlock_step b22 h2135
    have b24 : selbergScaledBlock 100000000 2112 24 = 517812 := selbergScaledBlock_step b23 h2136
    have b25 : selbergScaledBlock 100000000 2112 25 = 564628 := selbergScaledBlock_step b24 h2137
    have b26 : selbergScaledBlock 100000000 2112 26 = 564628 := selbergScaledBlock_step b25 h2138
    have b27 : selbergScaledBlock 100000000 2112 27 = 640385 := selbergScaledBlock_step b26 h2139
    have b28 : selbergScaledBlock 100000000 2112 28 = 640385 := selbergScaledBlock_step b27 h2140
    have b29 : selbergScaledBlock 100000000 2112 29 = 687113 := selbergScaledBlock_step b28 h2141
    have b30 : selbergScaledBlock 100000000 2112 30 = 687113 := selbergScaledBlock_step b29 h2142
    have b31 : selbergScaledBlock 100000000 2112 31 = 733798 := selbergScaledBlock_step b30 h2143
    have b32 : selbergScaledBlock 100000000 2112 32 = 733798 := selbergScaledBlock_step b31 h2144
    exact b32
  ·
    have h2145 : selbergScaledTerm 100000000 2145 = 104166 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,11,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2146 : selbergScaledTerm 100000000 2146 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2147 : selbergScaledTerm 100000000 2147 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [19,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2148 : selbergScaledTerm 100000000 2148 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2149 : selbergScaledTerm 100000000 2149 = 54466 := by
      rw [selbergScaledTerm_of_factors _ _ [7,307] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2150 : selbergScaledTerm 100000000 2150 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2151 : selbergScaledTerm 100000000 2151 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2152 : selbergScaledTerm 100000000 2152 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2153 : selbergScaledTerm 100000000 2153 = 46468 := by
      rw [selbergScaledTerm_of_factors _ _ [2153] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2154 : selbergScaledTerm 100000000 2154 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2155 : selbergScaledTerm 100000000 2155 = 58139 := by
      rw [selbergScaledTerm_of_factors _ _ [5,431] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2156 : selbergScaledTerm 100000000 2156 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2157 : selbergScaledTerm 100000000 2157 = 69637 := by
      rw [selbergScaledTerm_of_factors _ _ [3,719] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2158 : selbergScaledTerm 100000000 2158 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2159 : selbergScaledTerm 100000000 2159 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [17,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2160 : selbergScaledTerm 100000000 2160 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2161 : selbergScaledTerm 100000000 2161 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [2161] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2162 : selbergScaledTerm 100000000 2162 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2163 : selbergScaledTerm 100000000 2163 = 81699 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2164 : selbergScaledTerm 100000000 2164 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2165 : selbergScaledTerm 100000000 2165 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [5,433] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2166 : selbergScaledTerm 100000000 2166 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2167 : selbergScaledTerm 100000000 2167 = 51020 := by
      rw [selbergScaledTerm_of_factors _ _ [11,197] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2168 : selbergScaledTerm 100000000 2168 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2169 : selbergScaledTerm 100000000 2169 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2170 : selbergScaledTerm 100000000 2170 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2171 : selbergScaledTerm 100000000 2171 = 50200 := by
      rw [selbergScaledTerm_of_factors _ _ [13,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2172 : selbergScaledTerm 100000000 2172 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2173 : selbergScaledTerm 100000000 2173 = 48076 := by
      rw [selbergScaledTerm_of_factors _ _ [41,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2174 : selbergScaledTerm 100000000 2174 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2175 : selbergScaledTerm 100000000 2175 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2176 : selbergScaledTerm 100000000 2176 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2144 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2144 1 = 104166 := selbergScaledBlock_step b0 h2145
    have b2 : selbergScaledBlock 100000000 2144 2 = 104166 := selbergScaledBlock_step b1 h2146
    have b3 : selbergScaledBlock 100000000 2144 3 = 153769 := selbergScaledBlock_step b2 h2147
    have b4 : selbergScaledBlock 100000000 2144 4 = 153769 := selbergScaledBlock_step b3 h2148
    have b5 : selbergScaledBlock 100000000 2144 5 = 208235 := selbergScaledBlock_step b4 h2149
    have b6 : selbergScaledBlock 100000000 2144 6 = 208235 := selbergScaledBlock_step b5 h2150
    have b7 : selbergScaledBlock 100000000 2144 7 = 208235 := selbergScaledBlock_step b6 h2151
    have b8 : selbergScaledBlock 100000000 2144 8 = 208235 := selbergScaledBlock_step b7 h2152
    have b9 : selbergScaledBlock 100000000 2144 9 = 254703 := selbergScaledBlock_step b8 h2153
    have b10 : selbergScaledBlock 100000000 2144 10 = 254703 := selbergScaledBlock_step b9 h2154
    have b11 : selbergScaledBlock 100000000 2144 11 = 312842 := selbergScaledBlock_step b10 h2155
    have b12 : selbergScaledBlock 100000000 2144 12 = 312842 := selbergScaledBlock_step b11 h2156
    have b13 : selbergScaledBlock 100000000 2144 13 = 382479 := selbergScaledBlock_step b12 h2157
    have b14 : selbergScaledBlock 100000000 2144 14 = 382479 := selbergScaledBlock_step b13 h2158
    have b15 : selbergScaledBlock 100000000 2144 15 = 432082 := selbergScaledBlock_step b14 h2159
    have b16 : selbergScaledBlock 100000000 2144 16 = 432082 := selbergScaledBlock_step b15 h2160
    have b17 : selbergScaledBlock 100000000 2144 17 = 478378 := selbergScaledBlock_step b16 h2161
    have b18 : selbergScaledBlock 100000000 2144 18 = 478378 := selbergScaledBlock_step b17 h2162
    have b19 : selbergScaledBlock 100000000 2144 19 = 560077 := selbergScaledBlock_step b18 h2163
    have b20 : selbergScaledBlock 100000000 2144 20 = 560077 := selbergScaledBlock_step b19 h2164
    have b21 : selbergScaledBlock 100000000 2144 21 = 617947 := selbergScaledBlock_step b20 h2165
    have b22 : selbergScaledBlock 100000000 2144 22 = 617947 := selbergScaledBlock_step b21 h2166
    have b23 : selbergScaledBlock 100000000 2144 23 = 668967 := selbergScaledBlock_step b22 h2167
    have b24 : selbergScaledBlock 100000000 2144 24 = 668967 := selbergScaledBlock_step b23 h2168
    have b25 : selbergScaledBlock 100000000 2144 25 = 668967 := selbergScaledBlock_step b24 h2169
    have b26 : selbergScaledBlock 100000000 2144 26 = 668967 := selbergScaledBlock_step b25 h2170
    have b27 : selbergScaledBlock 100000000 2144 27 = 719167 := selbergScaledBlock_step b26 h2171
    have b28 : selbergScaledBlock 100000000 2144 28 = 719167 := selbergScaledBlock_step b27 h2172
    have b29 : selbergScaledBlock 100000000 2144 29 = 767243 := selbergScaledBlock_step b28 h2173
    have b30 : selbergScaledBlock 100000000 2144 30 = 767243 := selbergScaledBlock_step b29 h2174
    have b31 : selbergScaledBlock 100000000 2144 31 = 767243 := selbergScaledBlock_step b30 h2175
    have b32 : selbergScaledBlock 100000000 2144 32 = 767243 := selbergScaledBlock_step b31 h2176
    exact b32
  ·
    have h2177 : selbergScaledTerm 100000000 2177 = 53763 := by
      rw [selbergScaledTerm_of_factors _ _ [7,311] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2178 : selbergScaledTerm 100000000 2178 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2179 : selbergScaledTerm 100000000 2179 = 45913 := by
      rw [selbergScaledTerm_of_factors _ _ [2179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2180 : selbergScaledTerm 100000000 2180 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2181 : selbergScaledTerm 100000000 2181 = 68870 := by
      rw [selbergScaledTerm_of_factors _ _ [3,727] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2182 : selbergScaledTerm 100000000 2182 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2183 : selbergScaledTerm 100000000 2183 = 47892 := by
      rw [selbergScaledTerm_of_factors _ _ [37,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2184 : selbergScaledTerm 100000000 2184 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2185 : selbergScaledTerm 100000000 2185 = 63131 := by
      rw [selbergScaledTerm_of_factors _ _ [5,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2186 : selbergScaledTerm 100000000 2186 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2187 : selbergScaledTerm 100000000 2187 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,3,3] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2188 : selbergScaledTerm 100000000 2188 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2189 : selbergScaledTerm 100000000 2189 = 50505 := by
      rw [selbergScaledTerm_of_factors _ _ [11,199] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2190 : selbergScaledTerm 100000000 2190 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2191 : selbergScaledTerm 100000000 2191 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [7,313] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2192 : selbergScaledTerm 100000000 2192 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2193 : selbergScaledTerm 100000000 2193 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2194 : selbergScaledTerm 100000000 2194 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2195 : selbergScaledTerm 100000000 2195 = 57077 := by
      rw [selbergScaledTerm_of_factors _ _ [5,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2196 : selbergScaledTerm 100000000 2196 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2197 : selbergScaledTerm 100000000 2197 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [13,13,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2198 : selbergScaledTerm 100000000 2198 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2199 : selbergScaledTerm 100000000 2199 = 68306 := by
      rw [selbergScaledTerm_of_factors _ _ [3,733] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2200 : selbergScaledTerm 100000000 2200 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2201 : selbergScaledTerm 100000000 2201 = 47619 := by
      rw [selbergScaledTerm_of_factors _ _ [31,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2202 : selbergScaledTerm 100000000 2202 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2203 : selbergScaledTerm 100000000 2203 = 45413 := by
      rw [selbergScaledTerm_of_factors _ _ [2203] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2204 : selbergScaledTerm 100000000 2204 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2205 : selbergScaledTerm 100000000 2205 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2206 : selbergScaledTerm 100000000 2206 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2207 : selbergScaledTerm 100000000 2207 = 45330 := by
      rw [selbergScaledTerm_of_factors _ _ [2207] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2208 : selbergScaledTerm 100000000 2208 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2176 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2176 1 = 53763 := selbergScaledBlock_step b0 h2177
    have b2 : selbergScaledBlock 100000000 2176 2 = 53763 := selbergScaledBlock_step b1 h2178
    have b3 : selbergScaledBlock 100000000 2176 3 = 99676 := selbergScaledBlock_step b2 h2179
    have b4 : selbergScaledBlock 100000000 2176 4 = 99676 := selbergScaledBlock_step b3 h2180
    have b5 : selbergScaledBlock 100000000 2176 5 = 168546 := selbergScaledBlock_step b4 h2181
    have b6 : selbergScaledBlock 100000000 2176 6 = 168546 := selbergScaledBlock_step b5 h2182
    have b7 : selbergScaledBlock 100000000 2176 7 = 216438 := selbergScaledBlock_step b6 h2183
    have b8 : selbergScaledBlock 100000000 2176 8 = 216438 := selbergScaledBlock_step b7 h2184
    have b9 : selbergScaledBlock 100000000 2176 9 = 279569 := selbergScaledBlock_step b8 h2185
    have b10 : selbergScaledBlock 100000000 2176 10 = 279569 := selbergScaledBlock_step b9 h2186
    have b11 : selbergScaledBlock 100000000 2176 11 = 279569 := selbergScaledBlock_step b10 h2187
    have b12 : selbergScaledBlock 100000000 2176 12 = 279569 := selbergScaledBlock_step b11 h2188
    have b13 : selbergScaledBlock 100000000 2176 13 = 330074 := selbergScaledBlock_step b12 h2189
    have b14 : selbergScaledBlock 100000000 2176 14 = 330074 := selbergScaledBlock_step b13 h2190
    have b15 : selbergScaledBlock 100000000 2176 15 = 383492 := selbergScaledBlock_step b14 h2191
    have b16 : selbergScaledBlock 100000000 2176 16 = 383492 := selbergScaledBlock_step b15 h2192
    have b17 : selbergScaledBlock 100000000 2176 17 = 457896 := selbergScaledBlock_step b16 h2193
    have b18 : selbergScaledBlock 100000000 2176 18 = 457896 := selbergScaledBlock_step b17 h2194
    have b19 : selbergScaledBlock 100000000 2176 19 = 514973 := selbergScaledBlock_step b18 h2195
    have b20 : selbergScaledBlock 100000000 2176 20 = 514973 := selbergScaledBlock_step b19 h2196
    have b21 : selbergScaledBlock 100000000 2176 21 = 514973 := selbergScaledBlock_step b20 h2197
    have b22 : selbergScaledBlock 100000000 2176 22 = 514973 := selbergScaledBlock_step b21 h2198
    have b23 : selbergScaledBlock 100000000 2176 23 = 583279 := selbergScaledBlock_step b22 h2199
    have b24 : selbergScaledBlock 100000000 2176 24 = 583279 := selbergScaledBlock_step b23 h2200
    have b25 : selbergScaledBlock 100000000 2176 25 = 630898 := selbergScaledBlock_step b24 h2201
    have b26 : selbergScaledBlock 100000000 2176 26 = 630898 := selbergScaledBlock_step b25 h2202
    have b27 : selbergScaledBlock 100000000 2176 27 = 676311 := selbergScaledBlock_step b26 h2203
    have b28 : selbergScaledBlock 100000000 2176 28 = 676311 := selbergScaledBlock_step b27 h2204
    have b29 : selbergScaledBlock 100000000 2176 29 = 676311 := selbergScaledBlock_step b28 h2205
    have b30 : selbergScaledBlock 100000000 2176 30 = 676311 := selbergScaledBlock_step b29 h2206
    have b31 : selbergScaledBlock 100000000 2176 31 = 721641 := selbergScaledBlock_step b30 h2207
    have b32 : selbergScaledBlock 100000000 2176 32 = 721641 := selbergScaledBlock_step b31 h2208
    exact b32
  ·
    have h2209 : selbergScaledTerm 100000000 2209 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [47,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2210 : selbergScaledTerm 100000000 2210 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2211 : selbergScaledTerm 100000000 2211 = 75757 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2212 : selbergScaledTerm 100000000 2212 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2213 : selbergScaledTerm 100000000 2213 = 45207 := by
      rw [selbergScaledTerm_of_factors _ _ [2213] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2214 : selbergScaledTerm 100000000 2214 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2215 : selbergScaledTerm 100000000 2215 = 56561 := by
      rw [selbergScaledTerm_of_factors _ _ [5,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2216 : selbergScaledTerm 100000000 2216 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2217 : selbergScaledTerm 100000000 2217 = 67750 := by
      rw [selbergScaledTerm_of_factors _ _ [3,739] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2218 : selbergScaledTerm 100000000 2218 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2219 : selbergScaledTerm 100000000 2219 = 52742 := by
      rw [selbergScaledTerm_of_factors _ _ [7,317] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2220 : selbergScaledTerm 100000000 2220 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2221 : selbergScaledTerm 100000000 2221 = 45045 := by
      rw [selbergScaledTerm_of_factors _ _ [2221] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2222 : selbergScaledTerm 100000000 2222 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2223 : selbergScaledTerm 100000000 2223 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2224 : selbergScaledTerm 100000000 2224 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2225 : selbergScaledTerm 100000000 2225 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2226 : selbergScaledTerm 100000000 2226 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2227 : selbergScaledTerm 100000000 2227 = 48076 := by
      rw [selbergScaledTerm_of_factors _ _ [17,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2228 : selbergScaledTerm 100000000 2228 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2229 : selbergScaledTerm 100000000 2229 = 67385 := by
      rw [selbergScaledTerm_of_factors _ _ [3,743] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2230 : selbergScaledTerm 100000000 2230 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2231 : selbergScaledTerm 100000000 2231 = 47348 := by
      rw [selbergScaledTerm_of_factors _ _ [23,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2232 : selbergScaledTerm 100000000 2232 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2233 : selbergScaledTerm 100000000 2233 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2234 : selbergScaledTerm 100000000 2234 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2235 : selbergScaledTerm 100000000 2235 = 84459 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2236 : selbergScaledTerm 100000000 2236 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2237 : selbergScaledTerm 100000000 2237 = 44722 := by
      rw [selbergScaledTerm_of_factors _ _ [2237] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2238 : selbergScaledTerm 100000000 2238 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2239 : selbergScaledTerm 100000000 2239 = 44682 := by
      rw [selbergScaledTerm_of_factors _ _ [2239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2240 : selbergScaledTerm 100000000 2240 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2208 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2208 1 = 0 := selbergScaledBlock_step b0 h2209
    have b2 : selbergScaledBlock 100000000 2208 2 = 0 := selbergScaledBlock_step b1 h2210
    have b3 : selbergScaledBlock 100000000 2208 3 = 75757 := selbergScaledBlock_step b2 h2211
    have b4 : selbergScaledBlock 100000000 2208 4 = 75757 := selbergScaledBlock_step b3 h2212
    have b5 : selbergScaledBlock 100000000 2208 5 = 120964 := selbergScaledBlock_step b4 h2213
    have b6 : selbergScaledBlock 100000000 2208 6 = 120964 := selbergScaledBlock_step b5 h2214
    have b7 : selbergScaledBlock 100000000 2208 7 = 177525 := selbergScaledBlock_step b6 h2215
    have b8 : selbergScaledBlock 100000000 2208 8 = 177525 := selbergScaledBlock_step b7 h2216
    have b9 : selbergScaledBlock 100000000 2208 9 = 245275 := selbergScaledBlock_step b8 h2217
    have b10 : selbergScaledBlock 100000000 2208 10 = 245275 := selbergScaledBlock_step b9 h2218
    have b11 : selbergScaledBlock 100000000 2208 11 = 298017 := selbergScaledBlock_step b10 h2219
    have b12 : selbergScaledBlock 100000000 2208 12 = 298017 := selbergScaledBlock_step b11 h2220
    have b13 : selbergScaledBlock 100000000 2208 13 = 343062 := selbergScaledBlock_step b12 h2221
    have b14 : selbergScaledBlock 100000000 2208 14 = 343062 := selbergScaledBlock_step b13 h2222
    have b15 : selbergScaledBlock 100000000 2208 15 = 343062 := selbergScaledBlock_step b14 h2223
    have b16 : selbergScaledBlock 100000000 2208 16 = 343062 := selbergScaledBlock_step b15 h2224
    have b17 : selbergScaledBlock 100000000 2208 17 = 343062 := selbergScaledBlock_step b16 h2225
    have b18 : selbergScaledBlock 100000000 2208 18 = 343062 := selbergScaledBlock_step b17 h2226
    have b19 : selbergScaledBlock 100000000 2208 19 = 391138 := selbergScaledBlock_step b18 h2227
    have b20 : selbergScaledBlock 100000000 2208 20 = 391138 := selbergScaledBlock_step b19 h2228
    have b21 : selbergScaledBlock 100000000 2208 21 = 458523 := selbergScaledBlock_step b20 h2229
    have b22 : selbergScaledBlock 100000000 2208 22 = 458523 := selbergScaledBlock_step b21 h2230
    have b23 : selbergScaledBlock 100000000 2208 23 = 505871 := selbergScaledBlock_step b22 h2231
    have b24 : selbergScaledBlock 100000000 2208 24 = 505871 := selbergScaledBlock_step b23 h2232
    have b25 : selbergScaledBlock 100000000 2208 25 = 565394 := selbergScaledBlock_step b24 h2233
    have b26 : selbergScaledBlock 100000000 2208 26 = 565394 := selbergScaledBlock_step b25 h2234
    have b27 : selbergScaledBlock 100000000 2208 27 = 649853 := selbergScaledBlock_step b26 h2235
    have b28 : selbergScaledBlock 100000000 2208 28 = 649853 := selbergScaledBlock_step b27 h2236
    have b29 : selbergScaledBlock 100000000 2208 29 = 694575 := selbergScaledBlock_step b28 h2237
    have b30 : selbergScaledBlock 100000000 2208 30 = 694575 := selbergScaledBlock_step b29 h2238
    have b31 : selbergScaledBlock 100000000 2208 31 = 739257 := selbergScaledBlock_step b30 h2239
    have b32 : selbergScaledBlock 100000000 2208 32 = 739257 := selbergScaledBlock_step b31 h2240
    exact b32
  ·
    have h2241 : selbergScaledTerm 100000000 2241 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2242 : selbergScaledTerm 100000000 2242 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2243 : selbergScaledTerm 100000000 2243 = 44603 := by
      rw [selbergScaledTerm_of_factors _ _ [2243] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2244 : selbergScaledTerm 100000000 2244 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2245 : selbergScaledTerm 100000000 2245 = 55803 := by
      rw [selbergScaledTerm_of_factors _ _ [5,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2246 : selbergScaledTerm 100000000 2246 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2247 : selbergScaledTerm 100000000 2247 = 78616 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2248 : selbergScaledTerm 100000000 2248 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2249 : selbergScaledTerm 100000000 2249 = 48449 := by
      rw [selbergScaledTerm_of_factors _ _ [13,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2250 : selbergScaledTerm 100000000 2250 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2251 : selbergScaledTerm 100000000 2251 = 44444 := by
      rw [selbergScaledTerm_of_factors _ _ [2251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2252 : selbergScaledTerm 100000000 2252 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2253 : selbergScaledTerm 100000000 2253 = 66666 := by
      rw [selbergScaledTerm_of_factors _ _ [3,751] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2254 : selbergScaledTerm 100000000 2254 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2255 : selbergScaledTerm 100000000 2255 = 62500 := by
      rw [selbergScaledTerm_of_factors _ _ [5,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2256 : selbergScaledTerm 100000000 2256 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2257 : selbergScaledTerm 100000000 2257 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [37,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2258 : selbergScaledTerm 100000000 2258 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2259 : selbergScaledTerm 100000000 2259 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2260 : selbergScaledTerm 100000000 2260 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2261 : selbergScaledTerm 100000000 2261 = 57870 := by
      rw [selbergScaledTerm_of_factors _ _ [7,17,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2262 : selbergScaledTerm 100000000 2262 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2263 : selbergScaledTerm 100000000 2263 = 46296 := by
      rw [selbergScaledTerm_of_factors _ _ [31,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2264 : selbergScaledTerm 100000000 2264 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2265 : selbergScaledTerm 100000000 2265 = 83333 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2266 : selbergScaledTerm 100000000 2266 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2267 : selbergScaledTerm 100000000 2267 = 44130 := by
      rw [selbergScaledTerm_of_factors _ _ [2267] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2268 : selbergScaledTerm 100000000 2268 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2269 : selbergScaledTerm 100000000 2269 = 44091 := by
      rw [selbergScaledTerm_of_factors _ _ [2269] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2270 : selbergScaledTerm 100000000 2270 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2271 : selbergScaledTerm 100000000 2271 = 66137 := by
      rw [selbergScaledTerm_of_factors _ _ [3,757] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2272 : selbergScaledTerm 100000000 2272 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2240 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2240 1 = 0 := selbergScaledBlock_step b0 h2241
    have b2 : selbergScaledBlock 100000000 2240 2 = 0 := selbergScaledBlock_step b1 h2242
    have b3 : selbergScaledBlock 100000000 2240 3 = 44603 := selbergScaledBlock_step b2 h2243
    have b4 : selbergScaledBlock 100000000 2240 4 = 44603 := selbergScaledBlock_step b3 h2244
    have b5 : selbergScaledBlock 100000000 2240 5 = 100406 := selbergScaledBlock_step b4 h2245
    have b6 : selbergScaledBlock 100000000 2240 6 = 100406 := selbergScaledBlock_step b5 h2246
    have b7 : selbergScaledBlock 100000000 2240 7 = 179022 := selbergScaledBlock_step b6 h2247
    have b8 : selbergScaledBlock 100000000 2240 8 = 179022 := selbergScaledBlock_step b7 h2248
    have b9 : selbergScaledBlock 100000000 2240 9 = 227471 := selbergScaledBlock_step b8 h2249
    have b10 : selbergScaledBlock 100000000 2240 10 = 227471 := selbergScaledBlock_step b9 h2250
    have b11 : selbergScaledBlock 100000000 2240 11 = 271915 := selbergScaledBlock_step b10 h2251
    have b12 : selbergScaledBlock 100000000 2240 12 = 271915 := selbergScaledBlock_step b11 h2252
    have b13 : selbergScaledBlock 100000000 2240 13 = 338581 := selbergScaledBlock_step b12 h2253
    have b14 : selbergScaledBlock 100000000 2240 14 = 338581 := selbergScaledBlock_step b13 h2254
    have b15 : selbergScaledBlock 100000000 2240 15 = 401081 := selbergScaledBlock_step b14 h2255
    have b16 : selbergScaledBlock 100000000 2240 16 = 401081 := selbergScaledBlock_step b15 h2256
    have b17 : selbergScaledBlock 100000000 2240 17 = 447377 := selbergScaledBlock_step b16 h2257
    have b18 : selbergScaledBlock 100000000 2240 18 = 447377 := selbergScaledBlock_step b17 h2258
    have b19 : selbergScaledBlock 100000000 2240 19 = 447377 := selbergScaledBlock_step b18 h2259
    have b20 : selbergScaledBlock 100000000 2240 20 = 447377 := selbergScaledBlock_step b19 h2260
    have b21 : selbergScaledBlock 100000000 2240 21 = 505247 := selbergScaledBlock_step b20 h2261
    have b22 : selbergScaledBlock 100000000 2240 22 = 505247 := selbergScaledBlock_step b21 h2262
    have b23 : selbergScaledBlock 100000000 2240 23 = 551543 := selbergScaledBlock_step b22 h2263
    have b24 : selbergScaledBlock 100000000 2240 24 = 551543 := selbergScaledBlock_step b23 h2264
    have b25 : selbergScaledBlock 100000000 2240 25 = 634876 := selbergScaledBlock_step b24 h2265
    have b26 : selbergScaledBlock 100000000 2240 26 = 634876 := selbergScaledBlock_step b25 h2266
    have b27 : selbergScaledBlock 100000000 2240 27 = 679006 := selbergScaledBlock_step b26 h2267
    have b28 : selbergScaledBlock 100000000 2240 28 = 679006 := selbergScaledBlock_step b27 h2268
    have b29 : selbergScaledBlock 100000000 2240 29 = 723097 := selbergScaledBlock_step b28 h2269
    have b30 : selbergScaledBlock 100000000 2240 30 = 723097 := selbergScaledBlock_step b29 h2270
    have b31 : selbergScaledBlock 100000000 2240 31 = 789234 := selbergScaledBlock_step b30 h2271
    have b32 : selbergScaledBlock 100000000 2240 32 = 789234 := selbergScaledBlock_step b31 h2272
    exact b32
  ·
    have h2273 : selbergScaledTerm 100000000 2273 = 44014 := by
      rw [selbergScaledTerm_of_factors _ _ [2273] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2274 : selbergScaledTerm 100000000 2274 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2275 : selbergScaledTerm 100000000 2275 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2276 : selbergScaledTerm 100000000 2276 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2277 : selbergScaledTerm 100000000 2277 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2278 : selbergScaledTerm 100000000 2278 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2279 : selbergScaledTerm 100000000 2279 = 45787 := by
      rw [selbergScaledTerm_of_factors _ _ [43,53] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2280 : selbergScaledTerm 100000000 2280 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2281 : selbergScaledTerm 100000000 2281 = 43859 := by
      rw [selbergScaledTerm_of_factors _ _ [2281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2282 : selbergScaledTerm 100000000 2282 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2283 : selbergScaledTerm 100000000 2283 = 65789 := by
      rw [selbergScaledTerm_of_factors _ _ [3,761] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2284 : selbergScaledTerm 100000000 2284 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2285 : selbergScaledTerm 100000000 2285 = 54824 := by
      rw [selbergScaledTerm_of_factors _ _ [5,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2286 : selbergScaledTerm 100000000 2286 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2287 : selbergScaledTerm 100000000 2287 = 43744 := by
      rw [selbergScaledTerm_of_factors _ _ [2287] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2288 : selbergScaledTerm 100000000 2288 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2289 : selbergScaledTerm 100000000 2289 = 77160 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2290 : selbergScaledTerm 100000000 2290 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2291 : selbergScaledTerm 100000000 2291 = 45787 := by
      rw [selbergScaledTerm_of_factors _ _ [29,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2292 : selbergScaledTerm 100000000 2292 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2293 : selbergScaledTerm 100000000 2293 = 43630 := by
      rw [selbergScaledTerm_of_factors _ _ [2293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2294 : selbergScaledTerm 100000000 2294 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2295 : selbergScaledTerm 100000000 2295 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2296 : selbergScaledTerm 100000000 2296 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2297 : selbergScaledTerm 100000000 2297 = 43554 := by
      rw [selbergScaledTerm_of_factors _ _ [2297] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2298 : selbergScaledTerm 100000000 2298 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2299 : selbergScaledTerm 100000000 2299 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2300 : selbergScaledTerm 100000000 2300 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2301 : selbergScaledTerm 100000000 2301 = 71839 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2302 : selbergScaledTerm 100000000 2302 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h2303 : selbergScaledTerm 100000000 2303 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [7,7,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h2304 : selbergScaledTerm 100000000 2304 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 2272 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 2272 1 = 44014 := selbergScaledBlock_step b0 h2273
    have b2 : selbergScaledBlock 100000000 2272 2 = 44014 := selbergScaledBlock_step b1 h2274
    have b3 : selbergScaledBlock 100000000 2272 3 = 44014 := selbergScaledBlock_step b2 h2275
    have b4 : selbergScaledBlock 100000000 2272 4 = 44014 := selbergScaledBlock_step b3 h2276
    have b5 : selbergScaledBlock 100000000 2272 5 = 44014 := selbergScaledBlock_step b4 h2277
    have b6 : selbergScaledBlock 100000000 2272 6 = 44014 := selbergScaledBlock_step b5 h2278
    have b7 : selbergScaledBlock 100000000 2272 7 = 89801 := selbergScaledBlock_step b6 h2279
    have b8 : selbergScaledBlock 100000000 2272 8 = 89801 := selbergScaledBlock_step b7 h2280
    have b9 : selbergScaledBlock 100000000 2272 9 = 133660 := selbergScaledBlock_step b8 h2281
    have b10 : selbergScaledBlock 100000000 2272 10 = 133660 := selbergScaledBlock_step b9 h2282
    have b11 : selbergScaledBlock 100000000 2272 11 = 199449 := selbergScaledBlock_step b10 h2283
    have b12 : selbergScaledBlock 100000000 2272 12 = 199449 := selbergScaledBlock_step b11 h2284
    have b13 : selbergScaledBlock 100000000 2272 13 = 254273 := selbergScaledBlock_step b12 h2285
    have b14 : selbergScaledBlock 100000000 2272 14 = 254273 := selbergScaledBlock_step b13 h2286
    have b15 : selbergScaledBlock 100000000 2272 15 = 298017 := selbergScaledBlock_step b14 h2287
    have b16 : selbergScaledBlock 100000000 2272 16 = 298017 := selbergScaledBlock_step b15 h2288
    have b17 : selbergScaledBlock 100000000 2272 17 = 375177 := selbergScaledBlock_step b16 h2289
    have b18 : selbergScaledBlock 100000000 2272 18 = 375177 := selbergScaledBlock_step b17 h2290
    have b19 : selbergScaledBlock 100000000 2272 19 = 420964 := selbergScaledBlock_step b18 h2291
    have b20 : selbergScaledBlock 100000000 2272 20 = 420964 := selbergScaledBlock_step b19 h2292
    have b21 : selbergScaledBlock 100000000 2272 21 = 464594 := selbergScaledBlock_step b20 h2293
    have b22 : selbergScaledBlock 100000000 2272 22 = 464594 := selbergScaledBlock_step b21 h2294
    have b23 : selbergScaledBlock 100000000 2272 23 = 464594 := selbergScaledBlock_step b22 h2295
    have b24 : selbergScaledBlock 100000000 2272 24 = 464594 := selbergScaledBlock_step b23 h2296
    have b25 : selbergScaledBlock 100000000 2272 25 = 508148 := selbergScaledBlock_step b24 h2297
    have b26 : selbergScaledBlock 100000000 2272 26 = 508148 := selbergScaledBlock_step b25 h2298
    have b27 : selbergScaledBlock 100000000 2272 27 = 508148 := selbergScaledBlock_step b26 h2299
    have b28 : selbergScaledBlock 100000000 2272 28 = 508148 := selbergScaledBlock_step b27 h2300
    have b29 : selbergScaledBlock 100000000 2272 29 = 579987 := selbergScaledBlock_step b28 h2301
    have b30 : selbergScaledBlock 100000000 2272 30 = 579987 := selbergScaledBlock_step b29 h2302
    have b31 : selbergScaledBlock 100000000 2272 31 = 579987 := selbergScaledBlock_step b30 h2303
    have b32 : selbergScaledBlock 100000000 2272 32 = 579987 := selbergScaledBlock_step b31 h2304
    exact b32

end Subcubic.SelbergFinite
