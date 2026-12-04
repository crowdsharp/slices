import Subcubic.SelbergPrefixPart15

/-! Generated exact block masses; independent of previous prefix values. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.SelbergFinite

theorem block_table_17 :
    selbergScaledBlock 100000000 3040 32 = 570990 ∧
    selbergScaledBlock 100000000 3072 32 = 542943 ∧
    selbergScaledBlock 100000000 3104 32 = 541332 ∧
    selbergScaledBlock 100000000 3136 32 = 544396 ∧
    selbergScaledBlock 100000000 3168 32 = 411182 ∧
    selbergScaledBlock 100000000 3200 32 = 452510 ∧
    selbergScaledBlock 100000000 3232 6 = 121563 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h3041 : selbergScaledTerm 100000000 3041 = 32894 := by
      rw [selbergScaledTerm_of_factors _ _ [3041] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3042 : selbergScaledTerm 100000000 3042 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3043 : selbergScaledTerm 100000000 3043 = 35112 := by
      rw [selbergScaledTerm_of_factors _ _ [17,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3044 : selbergScaledTerm 100000000 3044 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3045 : selbergScaledTerm 100000000 3045 = 74404 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3046 : selbergScaledTerm 100000000 3046 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3047 : selbergScaledTerm 100000000 3047 = 36231 := by
      rw [selbergScaledTerm_of_factors _ _ [11,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3048 : selbergScaledTerm 100000000 3048 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3049 : selbergScaledTerm 100000000 3049 = 32808 := by
      rw [selbergScaledTerm_of_factors _ _ [3049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3050 : selbergScaledTerm 100000000 3050 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3051 : selbergScaledTerm 100000000 3051 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3052 : selbergScaledTerm 100000000 3052 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3053 : selbergScaledTerm 100000000 3053 = 34013 := by
      rw [selbergScaledTerm_of_factors _ _ [43,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3054 : selbergScaledTerm 100000000 3054 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3055 : selbergScaledTerm 100000000 3055 = 45289 := by
      rw [selbergScaledTerm_of_factors _ _ [5,13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3056 : selbergScaledTerm 100000000 3056 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3057 : selbergScaledTerm 100000000 3057 = 49115 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3058 : selbergScaledTerm 100000000 3058 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3059 : selbergScaledTerm 100000000 3059 = 42087 := by
      rw [selbergScaledTerm_of_factors _ _ [7,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3060 : selbergScaledTerm 100000000 3060 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3061 : selbergScaledTerm 100000000 3061 = 32679 := by
      rw [selbergScaledTerm_of_factors _ _ [3061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3062 : selbergScaledTerm 100000000 3062 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3063 : selbergScaledTerm 100000000 3063 = 49019 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1021] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3064 : selbergScaledTerm 100000000 3064 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3065 : selbergScaledTerm 100000000 3065 = 40849 := by
      rw [selbergScaledTerm_of_factors _ _ [5,613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3066 : selbergScaledTerm 100000000 3066 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3067 : selbergScaledTerm 100000000 3067 = 32615 := by
      rw [selbergScaledTerm_of_factors _ _ [3067] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3068 : selbergScaledTerm 100000000 3068 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3069 : selbergScaledTerm 100000000 3069 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3070 : selbergScaledTerm 100000000 3070 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3071 : selbergScaledTerm 100000000 3071 = 33875 := by
      rw [selbergScaledTerm_of_factors _ _ [37,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3072 : selbergScaledTerm 100000000 3072 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3040 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3040 1 = 32894 := selbergScaledBlock_step b0 h3041
    have b2 : selbergScaledBlock 100000000 3040 2 = 32894 := selbergScaledBlock_step b1 h3042
    have b3 : selbergScaledBlock 100000000 3040 3 = 68006 := selbergScaledBlock_step b2 h3043
    have b4 : selbergScaledBlock 100000000 3040 4 = 68006 := selbergScaledBlock_step b3 h3044
    have b5 : selbergScaledBlock 100000000 3040 5 = 142410 := selbergScaledBlock_step b4 h3045
    have b6 : selbergScaledBlock 100000000 3040 6 = 142410 := selbergScaledBlock_step b5 h3046
    have b7 : selbergScaledBlock 100000000 3040 7 = 178641 := selbergScaledBlock_step b6 h3047
    have b8 : selbergScaledBlock 100000000 3040 8 = 178641 := selbergScaledBlock_step b7 h3048
    have b9 : selbergScaledBlock 100000000 3040 9 = 211449 := selbergScaledBlock_step b8 h3049
    have b10 : selbergScaledBlock 100000000 3040 10 = 211449 := selbergScaledBlock_step b9 h3050
    have b11 : selbergScaledBlock 100000000 3040 11 = 211449 := selbergScaledBlock_step b10 h3051
    have b12 : selbergScaledBlock 100000000 3040 12 = 211449 := selbergScaledBlock_step b11 h3052
    have b13 : selbergScaledBlock 100000000 3040 13 = 245462 := selbergScaledBlock_step b12 h3053
    have b14 : selbergScaledBlock 100000000 3040 14 = 245462 := selbergScaledBlock_step b13 h3054
    have b15 : selbergScaledBlock 100000000 3040 15 = 290751 := selbergScaledBlock_step b14 h3055
    have b16 : selbergScaledBlock 100000000 3040 16 = 290751 := selbergScaledBlock_step b15 h3056
    have b17 : selbergScaledBlock 100000000 3040 17 = 339866 := selbergScaledBlock_step b16 h3057
    have b18 : selbergScaledBlock 100000000 3040 18 = 339866 := selbergScaledBlock_step b17 h3058
    have b19 : selbergScaledBlock 100000000 3040 19 = 381953 := selbergScaledBlock_step b18 h3059
    have b20 : selbergScaledBlock 100000000 3040 20 = 381953 := selbergScaledBlock_step b19 h3060
    have b21 : selbergScaledBlock 100000000 3040 21 = 414632 := selbergScaledBlock_step b20 h3061
    have b22 : selbergScaledBlock 100000000 3040 22 = 414632 := selbergScaledBlock_step b21 h3062
    have b23 : selbergScaledBlock 100000000 3040 23 = 463651 := selbergScaledBlock_step b22 h3063
    have b24 : selbergScaledBlock 100000000 3040 24 = 463651 := selbergScaledBlock_step b23 h3064
    have b25 : selbergScaledBlock 100000000 3040 25 = 504500 := selbergScaledBlock_step b24 h3065
    have b26 : selbergScaledBlock 100000000 3040 26 = 504500 := selbergScaledBlock_step b25 h3066
    have b27 : selbergScaledBlock 100000000 3040 27 = 537115 := selbergScaledBlock_step b26 h3067
    have b28 : selbergScaledBlock 100000000 3040 28 = 537115 := selbergScaledBlock_step b27 h3068
    have b29 : selbergScaledBlock 100000000 3040 29 = 537115 := selbergScaledBlock_step b28 h3069
    have b30 : selbergScaledBlock 100000000 3040 30 = 537115 := selbergScaledBlock_step b29 h3070
    have b31 : selbergScaledBlock 100000000 3040 31 = 570990 := selbergScaledBlock_step b30 h3071
    have b32 : selbergScaledBlock 100000000 3040 32 = 570990 := selbergScaledBlock_step b31 h3072
    exact b32
  ·
    have h3073 : selbergScaledTerm 100000000 3073 = 38051 := by
      rw [selbergScaledTerm_of_factors _ _ [7,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3074 : selbergScaledTerm 100000000 3074 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3075 : selbergScaledTerm 100000000 3075 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3076 : selbergScaledTerm 100000000 3076 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3077 : selbergScaledTerm 100000000 3077 = 34722 := by
      rw [selbergScaledTerm_of_factors _ _ [17,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3078 : selbergScaledTerm 100000000 3078 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3079 : selbergScaledTerm 100000000 3079 = 32488 := by
      rw [selbergScaledTerm_of_factors _ _ [3079] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3080 : selbergScaledTerm 100000000 3080 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3081 : selbergScaledTerm 100000000 3081 = 53418 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3082 : selbergScaledTerm 100000000 3082 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3083 : selbergScaledTerm 100000000 3083 = 32446 := by
      rw [selbergScaledTerm_of_factors _ _ [3083] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3084 : selbergScaledTerm 100000000 3084 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3085 : selbergScaledTerm 100000000 3085 = 40584 := by
      rw [selbergScaledTerm_of_factors _ _ [5,617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3086 : selbergScaledTerm 100000000 3086 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3087 : selbergScaledTerm 100000000 3087 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3088 : selbergScaledTerm 100000000 3088 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3089 : selbergScaledTerm 100000000 3089 = 32383 := by
      rw [selbergScaledTerm_of_factors _ _ [3089] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3090 : selbergScaledTerm 100000000 3090 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3091 : selbergScaledTerm 100000000 3091 = 35714 := by
      rw [selbergScaledTerm_of_factors _ _ [11,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3092 : selbergScaledTerm 100000000 3092 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3093 : selbergScaledTerm 100000000 3093 = 48543 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1031] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3094 : selbergScaledTerm 100000000 3094 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3095 : selbergScaledTerm 100000000 3095 = 40453 := by
      rw [selbergScaledTerm_of_factors _ _ [5,619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3096 : selbergScaledTerm 100000000 3096 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3097 : selbergScaledTerm 100000000 3097 = 34293 := by
      rw [selbergScaledTerm_of_factors _ _ [19,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3098 : selbergScaledTerm 100000000 3098 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3099 : selbergScaledTerm 100000000 3099 = 48449 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1033] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3100 : selbergScaledTerm 100000000 3100 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3101 : selbergScaledTerm 100000000 3101 = 37707 := by
      rw [selbergScaledTerm_of_factors _ _ [7,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3102 : selbergScaledTerm 100000000 3102 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3103 : selbergScaledTerm 100000000 3103 = 33692 := by
      rw [selbergScaledTerm_of_factors _ _ [29,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3104 : selbergScaledTerm 100000000 3104 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3072 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3072 1 = 38051 := selbergScaledBlock_step b0 h3073
    have b2 : selbergScaledBlock 100000000 3072 2 = 38051 := selbergScaledBlock_step b1 h3074
    have b3 : selbergScaledBlock 100000000 3072 3 = 38051 := selbergScaledBlock_step b2 h3075
    have b4 : selbergScaledBlock 100000000 3072 4 = 38051 := selbergScaledBlock_step b3 h3076
    have b5 : selbergScaledBlock 100000000 3072 5 = 72773 := selbergScaledBlock_step b4 h3077
    have b6 : selbergScaledBlock 100000000 3072 6 = 72773 := selbergScaledBlock_step b5 h3078
    have b7 : selbergScaledBlock 100000000 3072 7 = 105261 := selbergScaledBlock_step b6 h3079
    have b8 : selbergScaledBlock 100000000 3072 8 = 105261 := selbergScaledBlock_step b7 h3080
    have b9 : selbergScaledBlock 100000000 3072 9 = 158679 := selbergScaledBlock_step b8 h3081
    have b10 : selbergScaledBlock 100000000 3072 10 = 158679 := selbergScaledBlock_step b9 h3082
    have b11 : selbergScaledBlock 100000000 3072 11 = 191125 := selbergScaledBlock_step b10 h3083
    have b12 : selbergScaledBlock 100000000 3072 12 = 191125 := selbergScaledBlock_step b11 h3084
    have b13 : selbergScaledBlock 100000000 3072 13 = 231709 := selbergScaledBlock_step b12 h3085
    have b14 : selbergScaledBlock 100000000 3072 14 = 231709 := selbergScaledBlock_step b13 h3086
    have b15 : selbergScaledBlock 100000000 3072 15 = 231709 := selbergScaledBlock_step b14 h3087
    have b16 : selbergScaledBlock 100000000 3072 16 = 231709 := selbergScaledBlock_step b15 h3088
    have b17 : selbergScaledBlock 100000000 3072 17 = 264092 := selbergScaledBlock_step b16 h3089
    have b18 : selbergScaledBlock 100000000 3072 18 = 264092 := selbergScaledBlock_step b17 h3090
    have b19 : selbergScaledBlock 100000000 3072 19 = 299806 := selbergScaledBlock_step b18 h3091
    have b20 : selbergScaledBlock 100000000 3072 20 = 299806 := selbergScaledBlock_step b19 h3092
    have b21 : selbergScaledBlock 100000000 3072 21 = 348349 := selbergScaledBlock_step b20 h3093
    have b22 : selbergScaledBlock 100000000 3072 22 = 348349 := selbergScaledBlock_step b21 h3094
    have b23 : selbergScaledBlock 100000000 3072 23 = 388802 := selbergScaledBlock_step b22 h3095
    have b24 : selbergScaledBlock 100000000 3072 24 = 388802 := selbergScaledBlock_step b23 h3096
    have b25 : selbergScaledBlock 100000000 3072 25 = 423095 := selbergScaledBlock_step b24 h3097
    have b26 : selbergScaledBlock 100000000 3072 26 = 423095 := selbergScaledBlock_step b25 h3098
    have b27 : selbergScaledBlock 100000000 3072 27 = 471544 := selbergScaledBlock_step b26 h3099
    have b28 : selbergScaledBlock 100000000 3072 28 = 471544 := selbergScaledBlock_step b27 h3100
    have b29 : selbergScaledBlock 100000000 3072 29 = 509251 := selbergScaledBlock_step b28 h3101
    have b30 : selbergScaledBlock 100000000 3072 30 = 509251 := selbergScaledBlock_step b29 h3102
    have b31 : selbergScaledBlock 100000000 3072 31 = 542943 := selbergScaledBlock_step b30 h3103
    have b32 : selbergScaledBlock 100000000 3072 32 = 542943 := selbergScaledBlock_step b31 h3104
    exact b32
  ·
    have h3105 : selbergScaledTerm 100000000 3105 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3106 : selbergScaledTerm 100000000 3106 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3107 : selbergScaledTerm 100000000 3107 = 35014 := by
      rw [selbergScaledTerm_of_factors _ _ [13,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3108 : selbergScaledTerm 100000000 3108 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3109 : selbergScaledTerm 100000000 3109 = 32175 := by
      rw [selbergScaledTerm_of_factors _ _ [3109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3110 : selbergScaledTerm 100000000 3110 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3111 : selbergScaledTerm 100000000 3111 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [3,17,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3112 : selbergScaledTerm 100000000 3112 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3113 : selbergScaledTerm 100000000 3113 = 35460 := by
      rw [selbergScaledTerm_of_factors _ _ [11,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3114 : selbergScaledTerm 100000000 3114 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3115 : selbergScaledTerm 100000000 3115 = 47348 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3116 : selbergScaledTerm 100000000 3116 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3117 : selbergScaledTerm 100000000 3117 = 48169 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3118 : selbergScaledTerm 100000000 3118 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3119 : selbergScaledTerm 100000000 3119 = 32071 := by
      rw [selbergScaledTerm_of_factors _ _ [3119] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3120 : selbergScaledTerm 100000000 3120 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3121 : selbergScaledTerm 100000000 3121 = 32051 := by
      rw [selbergScaledTerm_of_factors _ _ [3121] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3122 : selbergScaledTerm 100000000 3122 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3123 : selbergScaledTerm 100000000 3123 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3124 : selbergScaledTerm 100000000 3124 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3125 : selbergScaledTerm 100000000 3125 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3126 : selbergScaledTerm 100000000 3126 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3127 : selbergScaledTerm 100000000 3127 = 33156 := by
      rw [selbergScaledTerm_of_factors _ _ [53,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3128 : selbergScaledTerm 100000000 3128 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3129 : selbergScaledTerm 100000000 3129 = 56306 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3130 : selbergScaledTerm 100000000 3130 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3131 : selbergScaledTerm 100000000 3131 = 33333 := by
      rw [selbergScaledTerm_of_factors _ _ [31,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3132 : selbergScaledTerm 100000000 3132 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3133 : selbergScaledTerm 100000000 3133 = 34722 := by
      rw [selbergScaledTerm_of_factors _ _ [13,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3134 : selbergScaledTerm 100000000 3134 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3135 : selbergScaledTerm 100000000 3135 = 69444 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3136 : selbergScaledTerm 100000000 3136 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3104 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3104 1 = 0 := selbergScaledBlock_step b0 h3105
    have b2 : selbergScaledBlock 100000000 3104 2 = 0 := selbergScaledBlock_step b1 h3106
    have b3 : selbergScaledBlock 100000000 3104 3 = 35014 := selbergScaledBlock_step b2 h3107
    have b4 : selbergScaledBlock 100000000 3104 4 = 35014 := selbergScaledBlock_step b3 h3108
    have b5 : selbergScaledBlock 100000000 3104 5 = 67189 := selbergScaledBlock_step b4 h3109
    have b6 : selbergScaledBlock 100000000 3104 6 = 67189 := selbergScaledBlock_step b5 h3110
    have b7 : selbergScaledBlock 100000000 3104 7 = 119272 := selbergScaledBlock_step b6 h3111
    have b8 : selbergScaledBlock 100000000 3104 8 = 119272 := selbergScaledBlock_step b7 h3112
    have b9 : selbergScaledBlock 100000000 3104 9 = 154732 := selbergScaledBlock_step b8 h3113
    have b10 : selbergScaledBlock 100000000 3104 10 = 154732 := selbergScaledBlock_step b9 h3114
    have b11 : selbergScaledBlock 100000000 3104 11 = 202080 := selbergScaledBlock_step b10 h3115
    have b12 : selbergScaledBlock 100000000 3104 12 = 202080 := selbergScaledBlock_step b11 h3116
    have b13 : selbergScaledBlock 100000000 3104 13 = 250249 := selbergScaledBlock_step b12 h3117
    have b14 : selbergScaledBlock 100000000 3104 14 = 250249 := selbergScaledBlock_step b13 h3118
    have b15 : selbergScaledBlock 100000000 3104 15 = 282320 := selbergScaledBlock_step b14 h3119
    have b16 : selbergScaledBlock 100000000 3104 16 = 282320 := selbergScaledBlock_step b15 h3120
    have b17 : selbergScaledBlock 100000000 3104 17 = 314371 := selbergScaledBlock_step b16 h3121
    have b18 : selbergScaledBlock 100000000 3104 18 = 314371 := selbergScaledBlock_step b17 h3122
    have b19 : selbergScaledBlock 100000000 3104 19 = 314371 := selbergScaledBlock_step b18 h3123
    have b20 : selbergScaledBlock 100000000 3104 20 = 314371 := selbergScaledBlock_step b19 h3124
    have b21 : selbergScaledBlock 100000000 3104 21 = 314371 := selbergScaledBlock_step b20 h3125
    have b22 : selbergScaledBlock 100000000 3104 22 = 314371 := selbergScaledBlock_step b21 h3126
    have b23 : selbergScaledBlock 100000000 3104 23 = 347527 := selbergScaledBlock_step b22 h3127
    have b24 : selbergScaledBlock 100000000 3104 24 = 347527 := selbergScaledBlock_step b23 h3128
    have b25 : selbergScaledBlock 100000000 3104 25 = 403833 := selbergScaledBlock_step b24 h3129
    have b26 : selbergScaledBlock 100000000 3104 26 = 403833 := selbergScaledBlock_step b25 h3130
    have b27 : selbergScaledBlock 100000000 3104 27 = 437166 := selbergScaledBlock_step b26 h3131
    have b28 : selbergScaledBlock 100000000 3104 28 = 437166 := selbergScaledBlock_step b27 h3132
    have b29 : selbergScaledBlock 100000000 3104 29 = 471888 := selbergScaledBlock_step b28 h3133
    have b30 : selbergScaledBlock 100000000 3104 30 = 471888 := selbergScaledBlock_step b29 h3134
    have b31 : selbergScaledBlock 100000000 3104 31 = 541332 := selbergScaledBlock_step b30 h3135
    have b32 : selbergScaledBlock 100000000 3104 32 = 541332 := selbergScaledBlock_step b31 h3136
    exact b32
  ·
    have h3137 : selbergScaledTerm 100000000 3137 = 31887 := by
      rw [selbergScaledTerm_of_factors _ _ [3137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3138 : selbergScaledTerm 100000000 3138 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3139 : selbergScaledTerm 100000000 3139 = 33068 := by
      rw [selbergScaledTerm_of_factors _ _ [43,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3140 : selbergScaledTerm 100000000 3140 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3141 : selbergScaledTerm 100000000 3141 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3142 : selbergScaledTerm 100000000 3142 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3143 : selbergScaledTerm 100000000 3143 = 37202 := by
      rw [selbergScaledTerm_of_factors _ _ [7,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3144 : selbergScaledTerm 100000000 3144 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3145 : selbergScaledTerm 100000000 3145 = 43402 := by
      rw [selbergScaledTerm_of_factors _ _ [5,17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3146 : selbergScaledTerm 100000000 3146 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3147 : selbergScaledTerm 100000000 3147 = 47709 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3148 : selbergScaledTerm 100000000 3148 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3149 : selbergScaledTerm 100000000 3149 = 32938 := by
      rw [selbergScaledTerm_of_factors _ _ [47,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3150 : selbergScaledTerm 100000000 3150 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3151 : selbergScaledTerm 100000000 3151 = 33422 := by
      rw [selbergScaledTerm_of_factors _ _ [23,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3152 : selbergScaledTerm 100000000 3152 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3153 : selbergScaledTerm 100000000 3153 = 47619 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1051] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3154 : selbergScaledTerm 100000000 3154 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3155 : selbergScaledTerm 100000000 3155 = 39682 := by
      rw [selbergScaledTerm_of_factors _ _ [5,631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3156 : selbergScaledTerm 100000000 3156 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3157 : selbergScaledTerm 100000000 3157 = 41666 := by
      rw [selbergScaledTerm_of_factors _ _ [7,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3158 : selbergScaledTerm 100000000 3158 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3159 : selbergScaledTerm 100000000 3159 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3160 : selbergScaledTerm 100000000 3160 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3161 : selbergScaledTerm 100000000 3161 = 33068 := by
      rw [selbergScaledTerm_of_factors _ _ [29,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3162 : selbergScaledTerm 100000000 3162 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3163 : selbergScaledTerm 100000000 3163 = 31625 := by
      rw [selbergScaledTerm_of_factors _ _ [3163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3164 : selbergScaledTerm 100000000 3164 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3165 : selbergScaledTerm 100000000 3165 = 59523 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3166 : selbergScaledTerm 100000000 3166 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3167 : selbergScaledTerm 100000000 3167 = 31585 := by
      rw [selbergScaledTerm_of_factors _ _ [3167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3168 : selbergScaledTerm 100000000 3168 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3136 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3136 1 = 31887 := selbergScaledBlock_step b0 h3137
    have b2 : selbergScaledBlock 100000000 3136 2 = 31887 := selbergScaledBlock_step b1 h3138
    have b3 : selbergScaledBlock 100000000 3136 3 = 64955 := selbergScaledBlock_step b2 h3139
    have b4 : selbergScaledBlock 100000000 3136 4 = 64955 := selbergScaledBlock_step b3 h3140
    have b5 : selbergScaledBlock 100000000 3136 5 = 64955 := selbergScaledBlock_step b4 h3141
    have b6 : selbergScaledBlock 100000000 3136 6 = 64955 := selbergScaledBlock_step b5 h3142
    have b7 : selbergScaledBlock 100000000 3136 7 = 102157 := selbergScaledBlock_step b6 h3143
    have b8 : selbergScaledBlock 100000000 3136 8 = 102157 := selbergScaledBlock_step b7 h3144
    have b9 : selbergScaledBlock 100000000 3136 9 = 145559 := selbergScaledBlock_step b8 h3145
    have b10 : selbergScaledBlock 100000000 3136 10 = 145559 := selbergScaledBlock_step b9 h3146
    have b11 : selbergScaledBlock 100000000 3136 11 = 193268 := selbergScaledBlock_step b10 h3147
    have b12 : selbergScaledBlock 100000000 3136 12 = 193268 := selbergScaledBlock_step b11 h3148
    have b13 : selbergScaledBlock 100000000 3136 13 = 226206 := selbergScaledBlock_step b12 h3149
    have b14 : selbergScaledBlock 100000000 3136 14 = 226206 := selbergScaledBlock_step b13 h3150
    have b15 : selbergScaledBlock 100000000 3136 15 = 259628 := selbergScaledBlock_step b14 h3151
    have b16 : selbergScaledBlock 100000000 3136 16 = 259628 := selbergScaledBlock_step b15 h3152
    have b17 : selbergScaledBlock 100000000 3136 17 = 307247 := selbergScaledBlock_step b16 h3153
    have b18 : selbergScaledBlock 100000000 3136 18 = 307247 := selbergScaledBlock_step b17 h3154
    have b19 : selbergScaledBlock 100000000 3136 19 = 346929 := selbergScaledBlock_step b18 h3155
    have b20 : selbergScaledBlock 100000000 3136 20 = 346929 := selbergScaledBlock_step b19 h3156
    have b21 : selbergScaledBlock 100000000 3136 21 = 388595 := selbergScaledBlock_step b20 h3157
    have b22 : selbergScaledBlock 100000000 3136 22 = 388595 := selbergScaledBlock_step b21 h3158
    have b23 : selbergScaledBlock 100000000 3136 23 = 388595 := selbergScaledBlock_step b22 h3159
    have b24 : selbergScaledBlock 100000000 3136 24 = 388595 := selbergScaledBlock_step b23 h3160
    have b25 : selbergScaledBlock 100000000 3136 25 = 421663 := selbergScaledBlock_step b24 h3161
    have b26 : selbergScaledBlock 100000000 3136 26 = 421663 := selbergScaledBlock_step b25 h3162
    have b27 : selbergScaledBlock 100000000 3136 27 = 453288 := selbergScaledBlock_step b26 h3163
    have b28 : selbergScaledBlock 100000000 3136 28 = 453288 := selbergScaledBlock_step b27 h3164
    have b29 : selbergScaledBlock 100000000 3136 29 = 512811 := selbergScaledBlock_step b28 h3165
    have b30 : selbergScaledBlock 100000000 3136 30 = 512811 := selbergScaledBlock_step b29 h3166
    have b31 : selbergScaledBlock 100000000 3136 31 = 544396 := selbergScaledBlock_step b30 h3167
    have b32 : selbergScaledBlock 100000000 3136 32 = 544396 := selbergScaledBlock_step b31 h3168
    exact b32
  ·
    have h3169 : selbergScaledTerm 100000000 3169 = 31565 := by
      rw [selbergScaledTerm_of_factors _ _ [3169] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3170 : selbergScaledTerm 100000000 3170 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3171 : selbergScaledTerm 100000000 3171 = 55555 := by
      rw [selbergScaledTerm_of_factors _ _ [3,7,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3172 : selbergScaledTerm 100000000 3172 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3173 : selbergScaledTerm 100000000 3173 = 33467 := by
      rw [selbergScaledTerm_of_factors _ _ [19,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3174 : selbergScaledTerm 100000000 3174 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3175 : selbergScaledTerm 100000000 3175 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3176 : selbergScaledTerm 100000000 3176 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3177 : selbergScaledTerm 100000000 3177 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3178 : selbergScaledTerm 100000000 3178 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3179 : selbergScaledTerm 100000000 3179 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [11,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3180 : selbergScaledTerm 100000000 3180 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3181 : selbergScaledTerm 100000000 3181 = 31446 := by
      rw [selbergScaledTerm_of_factors _ _ [3181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3182 : selbergScaledTerm 100000000 3182 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3183 : selbergScaledTerm 100000000 3183 = 47169 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3184 : selbergScaledTerm 100000000 3184 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3185 : selbergScaledTerm 100000000 3185 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [5,7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3186 : selbergScaledTerm 100000000 3186 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3187 : selbergScaledTerm 100000000 3187 = 31387 := by
      rw [selbergScaledTerm_of_factors _ _ [3187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3188 : selbergScaledTerm 100000000 3188 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3189 : selbergScaledTerm 100000000 3189 = 47080 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3190 : selbergScaledTerm 100000000 3190 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3191 : selbergScaledTerm 100000000 3191 = 31347 := by
      rw [selbergScaledTerm_of_factors _ _ [3191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3192 : selbergScaledTerm 100000000 3192 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3193 : selbergScaledTerm 100000000 3193 = 32679 := by
      rw [selbergScaledTerm_of_factors _ _ [31,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3194 : selbergScaledTerm 100000000 3194 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3195 : selbergScaledTerm 100000000 3195 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3196 : selbergScaledTerm 100000000 3196 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3197 : selbergScaledTerm 100000000 3197 = 32938 := by
      rw [selbergScaledTerm_of_factors _ _ [23,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3198 : selbergScaledTerm 100000000 3198 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3199 : selbergScaledTerm 100000000 3199 = 36549 := by
      rw [selbergScaledTerm_of_factors _ _ [7,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3200 : selbergScaledTerm 100000000 3200 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3168 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3168 1 = 31565 := selbergScaledBlock_step b0 h3169
    have b2 : selbergScaledBlock 100000000 3168 2 = 31565 := selbergScaledBlock_step b1 h3170
    have b3 : selbergScaledBlock 100000000 3168 3 = 87120 := selbergScaledBlock_step b2 h3171
    have b4 : selbergScaledBlock 100000000 3168 4 = 87120 := selbergScaledBlock_step b3 h3172
    have b5 : selbergScaledBlock 100000000 3168 5 = 120587 := selbergScaledBlock_step b4 h3173
    have b6 : selbergScaledBlock 100000000 3168 6 = 120587 := selbergScaledBlock_step b5 h3174
    have b7 : selbergScaledBlock 100000000 3168 7 = 120587 := selbergScaledBlock_step b6 h3175
    have b8 : selbergScaledBlock 100000000 3168 8 = 120587 := selbergScaledBlock_step b7 h3176
    have b9 : selbergScaledBlock 100000000 3168 9 = 120587 := selbergScaledBlock_step b8 h3177
    have b10 : selbergScaledBlock 100000000 3168 10 = 120587 := selbergScaledBlock_step b9 h3178
    have b11 : selbergScaledBlock 100000000 3168 11 = 120587 := selbergScaledBlock_step b10 h3179
    have b12 : selbergScaledBlock 100000000 3168 12 = 120587 := selbergScaledBlock_step b11 h3180
    have b13 : selbergScaledBlock 100000000 3168 13 = 152033 := selbergScaledBlock_step b12 h3181
    have b14 : selbergScaledBlock 100000000 3168 14 = 152033 := selbergScaledBlock_step b13 h3182
    have b15 : selbergScaledBlock 100000000 3168 15 = 199202 := selbergScaledBlock_step b14 h3183
    have b16 : selbergScaledBlock 100000000 3168 16 = 199202 := selbergScaledBlock_step b15 h3184
    have b17 : selbergScaledBlock 100000000 3168 17 = 199202 := selbergScaledBlock_step b16 h3185
    have b18 : selbergScaledBlock 100000000 3168 18 = 199202 := selbergScaledBlock_step b17 h3186
    have b19 : selbergScaledBlock 100000000 3168 19 = 230589 := selbergScaledBlock_step b18 h3187
    have b20 : selbergScaledBlock 100000000 3168 20 = 230589 := selbergScaledBlock_step b19 h3188
    have b21 : selbergScaledBlock 100000000 3168 21 = 277669 := selbergScaledBlock_step b20 h3189
    have b22 : selbergScaledBlock 100000000 3168 22 = 277669 := selbergScaledBlock_step b21 h3190
    have b23 : selbergScaledBlock 100000000 3168 23 = 309016 := selbergScaledBlock_step b22 h3191
    have b24 : selbergScaledBlock 100000000 3168 24 = 309016 := selbergScaledBlock_step b23 h3192
    have b25 : selbergScaledBlock 100000000 3168 25 = 341695 := selbergScaledBlock_step b24 h3193
    have b26 : selbergScaledBlock 100000000 3168 26 = 341695 := selbergScaledBlock_step b25 h3194
    have b27 : selbergScaledBlock 100000000 3168 27 = 341695 := selbergScaledBlock_step b26 h3195
    have b28 : selbergScaledBlock 100000000 3168 28 = 341695 := selbergScaledBlock_step b27 h3196
    have b29 : selbergScaledBlock 100000000 3168 29 = 374633 := selbergScaledBlock_step b28 h3197
    have b30 : selbergScaledBlock 100000000 3168 30 = 374633 := selbergScaledBlock_step b29 h3198
    have b31 : selbergScaledBlock 100000000 3168 31 = 411182 := selbergScaledBlock_step b30 h3199
    have b32 : selbergScaledBlock 100000000 3168 32 = 411182 := selbergScaledBlock_step b31 h3200
    exact b32
  ·
    have h3201 : selbergScaledTerm 100000000 3201 = 52083 := by
      rw [selbergScaledTerm_of_factors _ _ [3,11,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3202 : selbergScaledTerm 100000000 3202 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3203 : selbergScaledTerm 100000000 3203 = 31230 := by
      rw [selbergScaledTerm_of_factors _ _ [3203] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3204 : selbergScaledTerm 100000000 3204 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3205 : selbergScaledTerm 100000000 3205 = 39062 := by
      rw [selbergScaledTerm_of_factors _ _ [5,641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3206 : selbergScaledTerm 100000000 3206 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3207 : selbergScaledTerm 100000000 3207 = 46816 := by
      rw [selbergScaledTerm_of_factors _ _ [3,1069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3208 : selbergScaledTerm 100000000 3208 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3209 : selbergScaledTerm 100000000 3209 = 31172 := by
      rw [selbergScaledTerm_of_factors _ _ [3209] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3210 : selbergScaledTerm 100000000 3210 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3211 : selbergScaledTerm 100000000 3211 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [13,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3212 : selbergScaledTerm 100000000 3212 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3213 : selbergScaledTerm 100000000 3213 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3214 : selbergScaledTerm 100000000 3214 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3215 : selbergScaledTerm 100000000 3215 = 38940 := by
      rw [selbergScaledTerm_of_factors _ _ [5,643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3216 : selbergScaledTerm 100000000 3216 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3217 : selbergScaledTerm 100000000 3217 = 31094 := by
      rw [selbergScaledTerm_of_factors _ _ [3217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3218 : selbergScaledTerm 100000000 3218 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3219 : selbergScaledTerm 100000000 3219 = 49603 := by
      rw [selbergScaledTerm_of_factors _ _ [3,29,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3220 : selbergScaledTerm 100000000 3220 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3221 : selbergScaledTerm 100000000 3221 = 31055 := by
      rw [selbergScaledTerm_of_factors _ _ [3221] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3222 : selbergScaledTerm 100000000 3222 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3223 : selbergScaledTerm 100000000 3223 = 34246 := by
      rw [selbergScaledTerm_of_factors _ _ [11,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3224 : selbergScaledTerm 100000000 3224 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3225 : selbergScaledTerm 100000000 3225 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,5,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3226 : selbergScaledTerm 100000000 3226 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3227 : selbergScaledTerm 100000000 3227 = 36231 := by
      rw [selbergScaledTerm_of_factors _ _ [7,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3228 : selbergScaledTerm 100000000 3228 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3229 : selbergScaledTerm 100000000 3229 = 30978 := by
      rw [selbergScaledTerm_of_factors _ _ [3229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3230 : selbergScaledTerm 100000000 3230 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3231 : selbergScaledTerm 100000000 3231 = 0 := by
      rw [selbergScaledTerm_of_factors _ _ [3,3,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3232 : selbergScaledTerm 100000000 3232 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3200 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3200 1 = 52083 := selbergScaledBlock_step b0 h3201
    have b2 : selbergScaledBlock 100000000 3200 2 = 52083 := selbergScaledBlock_step b1 h3202
    have b3 : selbergScaledBlock 100000000 3200 3 = 83313 := selbergScaledBlock_step b2 h3203
    have b4 : selbergScaledBlock 100000000 3200 4 = 83313 := selbergScaledBlock_step b3 h3204
    have b5 : selbergScaledBlock 100000000 3200 5 = 122375 := selbergScaledBlock_step b4 h3205
    have b6 : selbergScaledBlock 100000000 3200 6 = 122375 := selbergScaledBlock_step b5 h3206
    have b7 : selbergScaledBlock 100000000 3200 7 = 169191 := selbergScaledBlock_step b6 h3207
    have b8 : selbergScaledBlock 100000000 3200 8 = 169191 := selbergScaledBlock_step b7 h3208
    have b9 : selbergScaledBlock 100000000 3200 9 = 200363 := selbergScaledBlock_step b8 h3209
    have b10 : selbergScaledBlock 100000000 3200 10 = 200363 := selbergScaledBlock_step b9 h3210
    have b11 : selbergScaledBlock 100000000 3200 11 = 200363 := selbergScaledBlock_step b10 h3211
    have b12 : selbergScaledBlock 100000000 3200 12 = 200363 := selbergScaledBlock_step b11 h3212
    have b13 : selbergScaledBlock 100000000 3200 13 = 200363 := selbergScaledBlock_step b12 h3213
    have b14 : selbergScaledBlock 100000000 3200 14 = 200363 := selbergScaledBlock_step b13 h3214
    have b15 : selbergScaledBlock 100000000 3200 15 = 239303 := selbergScaledBlock_step b14 h3215
    have b16 : selbergScaledBlock 100000000 3200 16 = 239303 := selbergScaledBlock_step b15 h3216
    have b17 : selbergScaledBlock 100000000 3200 17 = 270397 := selbergScaledBlock_step b16 h3217
    have b18 : selbergScaledBlock 100000000 3200 18 = 270397 := selbergScaledBlock_step b17 h3218
    have b19 : selbergScaledBlock 100000000 3200 19 = 320000 := selbergScaledBlock_step b18 h3219
    have b20 : selbergScaledBlock 100000000 3200 20 = 320000 := selbergScaledBlock_step b19 h3220
    have b21 : selbergScaledBlock 100000000 3200 21 = 351055 := selbergScaledBlock_step b20 h3221
    have b22 : selbergScaledBlock 100000000 3200 22 = 351055 := selbergScaledBlock_step b21 h3222
    have b23 : selbergScaledBlock 100000000 3200 23 = 385301 := selbergScaledBlock_step b22 h3223
    have b24 : selbergScaledBlock 100000000 3200 24 = 385301 := selbergScaledBlock_step b23 h3224
    have b25 : selbergScaledBlock 100000000 3200 25 = 385301 := selbergScaledBlock_step b24 h3225
    have b26 : selbergScaledBlock 100000000 3200 26 = 385301 := selbergScaledBlock_step b25 h3226
    have b27 : selbergScaledBlock 100000000 3200 27 = 421532 := selbergScaledBlock_step b26 h3227
    have b28 : selbergScaledBlock 100000000 3200 28 = 421532 := selbergScaledBlock_step b27 h3228
    have b29 : selbergScaledBlock 100000000 3200 29 = 452510 := selbergScaledBlock_step b28 h3229
    have b30 : selbergScaledBlock 100000000 3200 30 = 452510 := selbergScaledBlock_step b29 h3230
    have b31 : selbergScaledBlock 100000000 3200 31 = 452510 := selbergScaledBlock_step b30 h3231
    have b32 : selbergScaledBlock 100000000 3200 32 = 452510 := selbergScaledBlock_step b31 h3232
    exact b32
  ·
    have h3233 : selbergScaledTerm 100000000 3233 = 32051 := by
      rw [selbergScaledTerm_of_factors _ _ [53,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3234 : selbergScaledTerm 100000000 3234 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3235 : selbergScaledTerm 100000000 3235 = 38699 := by
      rw [selbergScaledTerm_of_factors _ _ [5,647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3236 : selbergScaledTerm 100000000 3236 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3237 : selbergScaledTerm 100000000 3237 = 50813 := by
      rw [selbergScaledTerm_of_factors _ _ [3,13,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3238 : selbergScaledTerm 100000000 3238 = 0 := by
      exact selbergScaledTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : selbergScaledBlock 100000000 3232 0 = 0 := by rw [selbergScaledBlock]
    have b1 : selbergScaledBlock 100000000 3232 1 = 32051 := selbergScaledBlock_step b0 h3233
    have b2 : selbergScaledBlock 100000000 3232 2 = 32051 := selbergScaledBlock_step b1 h3234
    have b3 : selbergScaledBlock 100000000 3232 3 = 70750 := selbergScaledBlock_step b2 h3235
    have b4 : selbergScaledBlock 100000000 3232 4 = 70750 := selbergScaledBlock_step b3 h3236
    have b5 : selbergScaledBlock 100000000 3232 5 = 121563 := selbergScaledBlock_step b4 h3237
    have b6 : selbergScaledBlock 100000000 3232 6 = 121563 := selbergScaledBlock_step b5 h3238
    exact b6

end Subcubic.SelbergFinite
