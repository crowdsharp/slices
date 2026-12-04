import Subcubic.UpsilonPrefixPart14

/-! Generated exact upward-rounded Upsilon block masses. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic.UpsilonFinite

theorem block_table_16 :
    upsilonUpperBlock 100000000 3040 32 = 2174852364 ∧
    upsilonUpperBlock 100000000 3072 32 = 1965392508 ∧
    upsilonUpperBlock 100000000 3104 32 = 2180257752 ∧
    upsilonUpperBlock 100000000 3136 32 = 2069343754 ∧
    upsilonUpperBlock 100000000 3168 32 = 1537025763 ∧
    upsilonUpperBlock 100000000 3200 32 = 1727547079 ∧
    upsilonUpperBlock 100000000 3232 32 = 2410839263 ∧
    upsilonUpperBlock 100000000 3264 32 = 1731793951 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h3041 : upsilonUpperTerm 100000000 3041 = 100065790 := by
      rw [upsilonUpperTerm_of_factors _ _ [3041] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3042 : upsilonUpperTerm 100000000 3042 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3043 : upsilonUpperTerm 100000000 3043 = 113764045 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,179] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3044 : upsilonUpperTerm 100000000 3044 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3045 : upsilonUpperTerm 100000000 3045 = 428571429 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,29] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3046 : upsilonUpperTerm 100000000 3046 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3047 : upsilonUpperTerm 100000000 3047 = 120869566 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,277] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3048 : upsilonUpperTerm 100000000 3048 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3049 : upsilonUpperTerm 100000000 3049 = 100065617 := by
      rw [upsilonUpperTerm_of_factors _ _ [3049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3050 : upsilonUpperTerm 100000000 3050 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3051 : upsilonUpperTerm 100000000 3051 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3052 : upsilonUpperTerm 100000000 3052 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3053 : upsilonUpperTerm 100000000 3053 = 107755103 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3054 : upsilonUpperTerm 100000000 3054 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3055 : upsilonUpperTerm 100000000 3055 = 182608696 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,13,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3056 : upsilonUpperTerm 100000000 3056 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3057 : upsilonUpperTerm 100000000 3057 = 200392928 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1019] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3058 : upsilonUpperTerm 100000000 3058 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3059 : upsilonUpperTerm 100000000 3059 = 161616162 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,19,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3060 : upsilonUpperTerm 100000000 3060 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3061 : upsilonUpperTerm 100000000 3061 = 100065360 := by
      rw [upsilonUpperTerm_of_factors _ _ [3061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3062 : upsilonUpperTerm 100000000 3062 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3063 : upsilonUpperTerm 100000000 3063 = 200392157 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1021] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3064 : upsilonUpperTerm 100000000 3064 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3065 : upsilonUpperTerm 100000000 3065 = 150490197 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,613] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3066 : upsilonUpperTerm 100000000 3066 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3067 : upsilonUpperTerm 100000000 3067 = 100065232 := by
      rw [upsilonUpperTerm_of_factors _ _ [3067] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3068 : upsilonUpperTerm 100000000 3068 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3069 : upsilonUpperTerm 100000000 3069 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,11,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3070 : upsilonUpperTerm 100000000 3070 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3071 : upsilonUpperTerm 100000000 3071 = 108130082 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3072 : upsilonUpperTerm 100000000 3072 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3040 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3040 1 = 100065790 := upsilonUpperBlock_step b0 h3041
    have b2 : upsilonUpperBlock 100000000 3040 2 = 100065790 := upsilonUpperBlock_step b1 h3042
    have b3 : upsilonUpperBlock 100000000 3040 3 = 213829835 := upsilonUpperBlock_step b2 h3043
    have b4 : upsilonUpperBlock 100000000 3040 4 = 213829835 := upsilonUpperBlock_step b3 h3044
    have b5 : upsilonUpperBlock 100000000 3040 5 = 642401264 := upsilonUpperBlock_step b4 h3045
    have b6 : upsilonUpperBlock 100000000 3040 6 = 642401264 := upsilonUpperBlock_step b5 h3046
    have b7 : upsilonUpperBlock 100000000 3040 7 = 763270830 := upsilonUpperBlock_step b6 h3047
    have b8 : upsilonUpperBlock 100000000 3040 8 = 763270830 := upsilonUpperBlock_step b7 h3048
    have b9 : upsilonUpperBlock 100000000 3040 9 = 863336447 := upsilonUpperBlock_step b8 h3049
    have b10 : upsilonUpperBlock 100000000 3040 10 = 863336447 := upsilonUpperBlock_step b9 h3050
    have b11 : upsilonUpperBlock 100000000 3040 11 = 863336447 := upsilonUpperBlock_step b10 h3051
    have b12 : upsilonUpperBlock 100000000 3040 12 = 863336447 := upsilonUpperBlock_step b11 h3052
    have b13 : upsilonUpperBlock 100000000 3040 13 = 971091550 := upsilonUpperBlock_step b12 h3053
    have b14 : upsilonUpperBlock 100000000 3040 14 = 971091550 := upsilonUpperBlock_step b13 h3054
    have b15 : upsilonUpperBlock 100000000 3040 15 = 1153700246 := upsilonUpperBlock_step b14 h3055
    have b16 : upsilonUpperBlock 100000000 3040 16 = 1153700246 := upsilonUpperBlock_step b15 h3056
    have b17 : upsilonUpperBlock 100000000 3040 17 = 1354093174 := upsilonUpperBlock_step b16 h3057
    have b18 : upsilonUpperBlock 100000000 3040 18 = 1354093174 := upsilonUpperBlock_step b17 h3058
    have b19 : upsilonUpperBlock 100000000 3040 19 = 1515709336 := upsilonUpperBlock_step b18 h3059
    have b20 : upsilonUpperBlock 100000000 3040 20 = 1515709336 := upsilonUpperBlock_step b19 h3060
    have b21 : upsilonUpperBlock 100000000 3040 21 = 1615774696 := upsilonUpperBlock_step b20 h3061
    have b22 : upsilonUpperBlock 100000000 3040 22 = 1615774696 := upsilonUpperBlock_step b21 h3062
    have b23 : upsilonUpperBlock 100000000 3040 23 = 1816166853 := upsilonUpperBlock_step b22 h3063
    have b24 : upsilonUpperBlock 100000000 3040 24 = 1816166853 := upsilonUpperBlock_step b23 h3064
    have b25 : upsilonUpperBlock 100000000 3040 25 = 1966657050 := upsilonUpperBlock_step b24 h3065
    have b26 : upsilonUpperBlock 100000000 3040 26 = 1966657050 := upsilonUpperBlock_step b25 h3066
    have b27 : upsilonUpperBlock 100000000 3040 27 = 2066722282 := upsilonUpperBlock_step b26 h3067
    have b28 : upsilonUpperBlock 100000000 3040 28 = 2066722282 := upsilonUpperBlock_step b27 h3068
    have b29 : upsilonUpperBlock 100000000 3040 29 = 2066722282 := upsilonUpperBlock_step b28 h3069
    have b30 : upsilonUpperBlock 100000000 3040 30 = 2066722282 := upsilonUpperBlock_step b29 h3070
    have b31 : upsilonUpperBlock 100000000 3040 31 = 2174852364 := upsilonUpperBlock_step b30 h3071
    have b32 : upsilonUpperBlock 100000000 3040 32 = 2174852364 := upsilonUpperBlock_step b31 h3072
    exact b32
  ·
    have h3073 : upsilonUpperTerm 100000000 3073 = 133942162 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,439] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3074 : upsilonUpperTerm 100000000 3074 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3075 : upsilonUpperTerm 100000000 3075 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3076 : upsilonUpperTerm 100000000 3076 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3077 : upsilonUpperTerm 100000000 3077 = 113750001 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3078 : upsilonUpperTerm 100000000 3078 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3079 : upsilonUpperTerm 100000000 3079 = 100064978 := by
      rw [upsilonUpperTerm_of_factors _ _ [3079] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3080 : upsilonUpperTerm 100000000 3080 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3081 : upsilonUpperTerm 100000000 3081 = 239316240 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3082 : upsilonUpperTerm 100000000 3082 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3083 : upsilonUpperTerm 100000000 3083 = 100064893 := by
      rw [upsilonUpperTerm_of_factors _ _ [3083] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3084 : upsilonUpperTerm 100000000 3084 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3085 : upsilonUpperTerm 100000000 3085 = 150487013 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,617] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3086 : upsilonUpperTerm 100000000 3086 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3087 : upsilonUpperTerm 100000000 3087 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,7,7,7] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3088 : upsilonUpperTerm 100000000 3088 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3089 : upsilonUpperTerm 100000000 3089 = 100064767 := by
      rw [upsilonUpperTerm_of_factors _ _ [3089] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3090 : upsilonUpperTerm 100000000 3090 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3091 : upsilonUpperTerm 100000000 3091 = 120857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,281] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3092 : upsilonUpperTerm 100000000 3092 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3093 : upsilonUpperTerm 100000000 3093 = 200388350 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1031] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3094 : upsilonUpperTerm 100000000 3094 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3095 : upsilonUpperTerm 100000000 3095 = 150485437 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,619] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3096 : upsilonUpperTerm 100000000 3096 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3097 : upsilonUpperTerm 100000000 3097 = 112482854 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3098 : upsilonUpperTerm 100000000 3098 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3099 : upsilonUpperTerm 100000000 3099 = 200387597 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1033] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3100 : upsilonUpperTerm 100000000 3100 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3101 : upsilonUpperTerm 100000000 3101 = 133936652 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,443] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3102 : upsilonUpperTerm 100000000 3102 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3103 : upsilonUpperTerm 100000000 3103 = 109164421 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,107] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3104 : upsilonUpperTerm 100000000 3104 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3072 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3072 1 = 133942162 := upsilonUpperBlock_step b0 h3073
    have b2 : upsilonUpperBlock 100000000 3072 2 = 133942162 := upsilonUpperBlock_step b1 h3074
    have b3 : upsilonUpperBlock 100000000 3072 3 = 133942162 := upsilonUpperBlock_step b2 h3075
    have b4 : upsilonUpperBlock 100000000 3072 4 = 133942162 := upsilonUpperBlock_step b3 h3076
    have b5 : upsilonUpperBlock 100000000 3072 5 = 247692163 := upsilonUpperBlock_step b4 h3077
    have b6 : upsilonUpperBlock 100000000 3072 6 = 247692163 := upsilonUpperBlock_step b5 h3078
    have b7 : upsilonUpperBlock 100000000 3072 7 = 347757141 := upsilonUpperBlock_step b6 h3079
    have b8 : upsilonUpperBlock 100000000 3072 8 = 347757141 := upsilonUpperBlock_step b7 h3080
    have b9 : upsilonUpperBlock 100000000 3072 9 = 587073381 := upsilonUpperBlock_step b8 h3081
    have b10 : upsilonUpperBlock 100000000 3072 10 = 587073381 := upsilonUpperBlock_step b9 h3082
    have b11 : upsilonUpperBlock 100000000 3072 11 = 687138274 := upsilonUpperBlock_step b10 h3083
    have b12 : upsilonUpperBlock 100000000 3072 12 = 687138274 := upsilonUpperBlock_step b11 h3084
    have b13 : upsilonUpperBlock 100000000 3072 13 = 837625287 := upsilonUpperBlock_step b12 h3085
    have b14 : upsilonUpperBlock 100000000 3072 14 = 837625287 := upsilonUpperBlock_step b13 h3086
    have b15 : upsilonUpperBlock 100000000 3072 15 = 837625287 := upsilonUpperBlock_step b14 h3087
    have b16 : upsilonUpperBlock 100000000 3072 16 = 837625287 := upsilonUpperBlock_step b15 h3088
    have b17 : upsilonUpperBlock 100000000 3072 17 = 937690054 := upsilonUpperBlock_step b16 h3089
    have b18 : upsilonUpperBlock 100000000 3072 18 = 937690054 := upsilonUpperBlock_step b17 h3090
    have b19 : upsilonUpperBlock 100000000 3072 19 = 1058547197 := upsilonUpperBlock_step b18 h3091
    have b20 : upsilonUpperBlock 100000000 3072 20 = 1058547197 := upsilonUpperBlock_step b19 h3092
    have b21 : upsilonUpperBlock 100000000 3072 21 = 1258935547 := upsilonUpperBlock_step b20 h3093
    have b22 : upsilonUpperBlock 100000000 3072 22 = 1258935547 := upsilonUpperBlock_step b21 h3094
    have b23 : upsilonUpperBlock 100000000 3072 23 = 1409420984 := upsilonUpperBlock_step b22 h3095
    have b24 : upsilonUpperBlock 100000000 3072 24 = 1409420984 := upsilonUpperBlock_step b23 h3096
    have b25 : upsilonUpperBlock 100000000 3072 25 = 1521903838 := upsilonUpperBlock_step b24 h3097
    have b26 : upsilonUpperBlock 100000000 3072 26 = 1521903838 := upsilonUpperBlock_step b25 h3098
    have b27 : upsilonUpperBlock 100000000 3072 27 = 1722291435 := upsilonUpperBlock_step b26 h3099
    have b28 : upsilonUpperBlock 100000000 3072 28 = 1722291435 := upsilonUpperBlock_step b27 h3100
    have b29 : upsilonUpperBlock 100000000 3072 29 = 1856228087 := upsilonUpperBlock_step b28 h3101
    have b30 : upsilonUpperBlock 100000000 3072 30 = 1856228087 := upsilonUpperBlock_step b29 h3102
    have b31 : upsilonUpperBlock 100000000 3072 31 = 1965392508 := upsilonUpperBlock_step b30 h3103
    have b32 : upsilonUpperBlock 100000000 3072 32 = 1965392508 := upsilonUpperBlock_step b31 h3104
    exact b32
  ·
    have h3105 : upsilonUpperTerm 100000000 3105 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,5,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3106 : upsilonUpperTerm 100000000 3106 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3107 : upsilonUpperTerm 100000000 3107 = 117647059 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,239] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3108 : upsilonUpperTerm 100000000 3108 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3109 : upsilonUpperTerm 100000000 3109 = 100064351 := by
      rw [upsilonUpperTerm_of_factors _ _ [3109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3110 : upsilonUpperTerm 100000000 3110 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3111 : upsilonUpperTerm 100000000 3111 = 232500001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,17,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3112 : upsilonUpperTerm 100000000 3112 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3113 : upsilonUpperTerm 100000000 3113 = 120851064 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,283] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3114 : upsilonUpperTerm 100000000 3114 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3115 : upsilonUpperTerm 100000000 3115 = 204545455 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3116 : upsilonUpperTerm 100000000 3116 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3117 : upsilonUpperTerm 100000000 3117 = 200385357 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1039] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3118 : upsilonUpperTerm 100000000 3118 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3119 : upsilonUpperTerm 100000000 3119 = 100064144 := by
      rw [upsilonUpperTerm_of_factors _ _ [3119] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3120 : upsilonUpperTerm 100000000 3120 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3121 : upsilonUpperTerm 100000000 3121 = 100064103 := by
      rw [upsilonUpperTerm_of_factors _ _ [3121] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3122 : upsilonUpperTerm 100000000 3122 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3123 : upsilonUpperTerm 100000000 3123 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,347] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3124 : upsilonUpperTerm 100000000 3124 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3125 : upsilonUpperTerm 100000000 3125 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,5,5,5] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3126 : upsilonUpperTerm 100000000 3126 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3127 : upsilonUpperTerm 100000000 3127 = 107427056 := by
      rw [upsilonUpperTerm_of_factors _ _ [53,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3128 : upsilonUpperTerm 100000000 3128 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3129 : upsilonUpperTerm 100000000 3129 = 270270271 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,149] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3130 : upsilonUpperTerm 100000000 3130 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3131 : upsilonUpperTerm 100000000 3131 = 108800001 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,101] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3132 : upsilonUpperTerm 100000000 3132 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3133 : upsilonUpperTerm 100000000 3133 = 117638889 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,241] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3134 : upsilonUpperTerm 100000000 3134 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3135 : upsilonUpperTerm 100000000 3135 = 400000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,11,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3136 : upsilonUpperTerm 100000000 3136 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3104 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3104 1 = 0 := upsilonUpperBlock_step b0 h3105
    have b2 : upsilonUpperBlock 100000000 3104 2 = 0 := upsilonUpperBlock_step b1 h3106
    have b3 : upsilonUpperBlock 100000000 3104 3 = 117647059 := upsilonUpperBlock_step b2 h3107
    have b4 : upsilonUpperBlock 100000000 3104 4 = 117647059 := upsilonUpperBlock_step b3 h3108
    have b5 : upsilonUpperBlock 100000000 3104 5 = 217711410 := upsilonUpperBlock_step b4 h3109
    have b6 : upsilonUpperBlock 100000000 3104 6 = 217711410 := upsilonUpperBlock_step b5 h3110
    have b7 : upsilonUpperBlock 100000000 3104 7 = 450211411 := upsilonUpperBlock_step b6 h3111
    have b8 : upsilonUpperBlock 100000000 3104 8 = 450211411 := upsilonUpperBlock_step b7 h3112
    have b9 : upsilonUpperBlock 100000000 3104 9 = 571062475 := upsilonUpperBlock_step b8 h3113
    have b10 : upsilonUpperBlock 100000000 3104 10 = 571062475 := upsilonUpperBlock_step b9 h3114
    have b11 : upsilonUpperBlock 100000000 3104 11 = 775607930 := upsilonUpperBlock_step b10 h3115
    have b12 : upsilonUpperBlock 100000000 3104 12 = 775607930 := upsilonUpperBlock_step b11 h3116
    have b13 : upsilonUpperBlock 100000000 3104 13 = 975993287 := upsilonUpperBlock_step b12 h3117
    have b14 : upsilonUpperBlock 100000000 3104 14 = 975993287 := upsilonUpperBlock_step b13 h3118
    have b15 : upsilonUpperBlock 100000000 3104 15 = 1076057431 := upsilonUpperBlock_step b14 h3119
    have b16 : upsilonUpperBlock 100000000 3104 16 = 1076057431 := upsilonUpperBlock_step b15 h3120
    have b17 : upsilonUpperBlock 100000000 3104 17 = 1176121534 := upsilonUpperBlock_step b16 h3121
    have b18 : upsilonUpperBlock 100000000 3104 18 = 1176121534 := upsilonUpperBlock_step b17 h3122
    have b19 : upsilonUpperBlock 100000000 3104 19 = 1176121534 := upsilonUpperBlock_step b18 h3123
    have b20 : upsilonUpperBlock 100000000 3104 20 = 1176121534 := upsilonUpperBlock_step b19 h3124
    have b21 : upsilonUpperBlock 100000000 3104 21 = 1176121534 := upsilonUpperBlock_step b20 h3125
    have b22 : upsilonUpperBlock 100000000 3104 22 = 1176121534 := upsilonUpperBlock_step b21 h3126
    have b23 : upsilonUpperBlock 100000000 3104 23 = 1283548590 := upsilonUpperBlock_step b22 h3127
    have b24 : upsilonUpperBlock 100000000 3104 24 = 1283548590 := upsilonUpperBlock_step b23 h3128
    have b25 : upsilonUpperBlock 100000000 3104 25 = 1553818861 := upsilonUpperBlock_step b24 h3129
    have b26 : upsilonUpperBlock 100000000 3104 26 = 1553818861 := upsilonUpperBlock_step b25 h3130
    have b27 : upsilonUpperBlock 100000000 3104 27 = 1662618862 := upsilonUpperBlock_step b26 h3131
    have b28 : upsilonUpperBlock 100000000 3104 28 = 1662618862 := upsilonUpperBlock_step b27 h3132
    have b29 : upsilonUpperBlock 100000000 3104 29 = 1780257751 := upsilonUpperBlock_step b28 h3133
    have b30 : upsilonUpperBlock 100000000 3104 30 = 1780257751 := upsilonUpperBlock_step b29 h3134
    have b31 : upsilonUpperBlock 100000000 3104 31 = 2180257752 := upsilonUpperBlock_step b30 h3135
    have b32 : upsilonUpperBlock 100000000 3104 32 = 2180257752 := upsilonUpperBlock_step b31 h3136
    exact b32
  ·
    have h3137 : upsilonUpperTerm 100000000 3137 = 100063776 := by
      rw [upsilonUpperTerm_of_factors _ _ [3137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3138 : upsilonUpperTerm 100000000 3138 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3139 : upsilonUpperTerm 100000000 3139 = 107671958 := by
      rw [upsilonUpperTerm_of_factors _ _ [43,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3140 : upsilonUpperTerm 100000000 3140 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3141 : upsilonUpperTerm 100000000 3141 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,349] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3142 : upsilonUpperTerm 100000000 3142 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3143 : upsilonUpperTerm 100000000 3143 = 133928572 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,449] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3144 : upsilonUpperTerm 100000000 3144 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3145 : upsilonUpperTerm 100000000 3145 = 178125001 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,17,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3146 : upsilonUpperTerm 100000000 3146 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3147 : upsilonUpperTerm 100000000 3147 = 200381680 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1049] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3148 : upsilonUpperTerm 100000000 3148 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3149 : upsilonUpperTerm 100000000 3149 = 107509882 := by
      rw [upsilonUpperTerm_of_factors _ _ [47,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3150 : upsilonUpperTerm 100000000 3150 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3151 : upsilonUpperTerm 100000000 3151 = 110695188 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,137] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3152 : upsilonUpperTerm 100000000 3152 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3153 : upsilonUpperTerm 100000000 3153 = 200380953 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1051] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3154 : upsilonUpperTerm 100000000 3154 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3155 : upsilonUpperTerm 100000000 3155 = 150476191 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,631] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3156 : upsilonUpperTerm 100000000 3156 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3157 : upsilonUpperTerm 100000000 3157 = 168000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,11,41] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3158 : upsilonUpperTerm 100000000 3158 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3159 : upsilonUpperTerm 100000000 3159 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,3,3,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3160 : upsilonUpperTerm 100000000 3160 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3161 : upsilonUpperTerm 100000000 3161 = 109126985 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,109] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3162 : upsilonUpperTerm 100000000 3162 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3163 : upsilonUpperTerm 100000000 3163 = 100063252 := by
      rw [upsilonUpperTerm_of_factors _ _ [3163] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3164 : upsilonUpperTerm 100000000 3164 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3165 : upsilonUpperTerm 100000000 3165 = 302857143 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,211] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3166 : upsilonUpperTerm 100000000 3166 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3167 : upsilonUpperTerm 100000000 3167 = 100063172 := by
      rw [upsilonUpperTerm_of_factors _ _ [3167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3168 : upsilonUpperTerm 100000000 3168 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3136 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3136 1 = 100063776 := upsilonUpperBlock_step b0 h3137
    have b2 : upsilonUpperBlock 100000000 3136 2 = 100063776 := upsilonUpperBlock_step b1 h3138
    have b3 : upsilonUpperBlock 100000000 3136 3 = 207735734 := upsilonUpperBlock_step b2 h3139
    have b4 : upsilonUpperBlock 100000000 3136 4 = 207735734 := upsilonUpperBlock_step b3 h3140
    have b5 : upsilonUpperBlock 100000000 3136 5 = 207735734 := upsilonUpperBlock_step b4 h3141
    have b6 : upsilonUpperBlock 100000000 3136 6 = 207735734 := upsilonUpperBlock_step b5 h3142
    have b7 : upsilonUpperBlock 100000000 3136 7 = 341664306 := upsilonUpperBlock_step b6 h3143
    have b8 : upsilonUpperBlock 100000000 3136 8 = 341664306 := upsilonUpperBlock_step b7 h3144
    have b9 : upsilonUpperBlock 100000000 3136 9 = 519789307 := upsilonUpperBlock_step b8 h3145
    have b10 : upsilonUpperBlock 100000000 3136 10 = 519789307 := upsilonUpperBlock_step b9 h3146
    have b11 : upsilonUpperBlock 100000000 3136 11 = 720170987 := upsilonUpperBlock_step b10 h3147
    have b12 : upsilonUpperBlock 100000000 3136 12 = 720170987 := upsilonUpperBlock_step b11 h3148
    have b13 : upsilonUpperBlock 100000000 3136 13 = 827680869 := upsilonUpperBlock_step b12 h3149
    have b14 : upsilonUpperBlock 100000000 3136 14 = 827680869 := upsilonUpperBlock_step b13 h3150
    have b15 : upsilonUpperBlock 100000000 3136 15 = 938376057 := upsilonUpperBlock_step b14 h3151
    have b16 : upsilonUpperBlock 100000000 3136 16 = 938376057 := upsilonUpperBlock_step b15 h3152
    have b17 : upsilonUpperBlock 100000000 3136 17 = 1138757010 := upsilonUpperBlock_step b16 h3153
    have b18 : upsilonUpperBlock 100000000 3136 18 = 1138757010 := upsilonUpperBlock_step b17 h3154
    have b19 : upsilonUpperBlock 100000000 3136 19 = 1289233201 := upsilonUpperBlock_step b18 h3155
    have b20 : upsilonUpperBlock 100000000 3136 20 = 1289233201 := upsilonUpperBlock_step b19 h3156
    have b21 : upsilonUpperBlock 100000000 3136 21 = 1457233202 := upsilonUpperBlock_step b20 h3157
    have b22 : upsilonUpperBlock 100000000 3136 22 = 1457233202 := upsilonUpperBlock_step b21 h3158
    have b23 : upsilonUpperBlock 100000000 3136 23 = 1457233202 := upsilonUpperBlock_step b22 h3159
    have b24 : upsilonUpperBlock 100000000 3136 24 = 1457233202 := upsilonUpperBlock_step b23 h3160
    have b25 : upsilonUpperBlock 100000000 3136 25 = 1566360187 := upsilonUpperBlock_step b24 h3161
    have b26 : upsilonUpperBlock 100000000 3136 26 = 1566360187 := upsilonUpperBlock_step b25 h3162
    have b27 : upsilonUpperBlock 100000000 3136 27 = 1666423439 := upsilonUpperBlock_step b26 h3163
    have b28 : upsilonUpperBlock 100000000 3136 28 = 1666423439 := upsilonUpperBlock_step b27 h3164
    have b29 : upsilonUpperBlock 100000000 3136 29 = 1969280582 := upsilonUpperBlock_step b28 h3165
    have b30 : upsilonUpperBlock 100000000 3136 30 = 1969280582 := upsilonUpperBlock_step b29 h3166
    have b31 : upsilonUpperBlock 100000000 3136 31 = 2069343754 := upsilonUpperBlock_step b30 h3167
    have b32 : upsilonUpperBlock 100000000 3136 32 = 2069343754 := upsilonUpperBlock_step b31 h3168
    exact b32
  ·
    have h3169 : upsilonUpperTerm 100000000 3169 = 100063132 := by
      rw [upsilonUpperTerm_of_factors _ _ [3169] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3170 : upsilonUpperTerm 100000000 3170 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3171 : upsilonUpperTerm 100000000 3171 = 270222223 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,7,151] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3172 : upsilonUpperTerm 100000000 3172 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3173 : upsilonUpperTerm 100000000 3173 = 112449800 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,167] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3174 : upsilonUpperTerm 100000000 3174 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3175 : upsilonUpperTerm 100000000 3175 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,127] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3176 : upsilonUpperTerm 100000000 3176 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3177 : upsilonUpperTerm 100000000 3177 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,353] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3178 : upsilonUpperTerm 100000000 3178 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3179 : upsilonUpperTerm 100000000 3179 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,17,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3180 : upsilonUpperTerm 100000000 3180 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3181 : upsilonUpperTerm 100000000 3181 = 100062894 := by
      rw [upsilonUpperTerm_of_factors _ _ [3181] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3182 : upsilonUpperTerm 100000000 3182 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3183 : upsilonUpperTerm 100000000 3183 = 200377359 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1061] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3184 : upsilonUpperTerm 100000000 3184 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3185 : upsilonUpperTerm 100000000 3185 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,7,7,13] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3186 : upsilonUpperTerm 100000000 3186 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3187 : upsilonUpperTerm 100000000 3187 = 100062775 := by
      rw [upsilonUpperTerm_of_factors _ _ [3187] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3188 : upsilonUpperTerm 100000000 3188 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3189 : upsilonUpperTerm 100000000 3189 = 200376648 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1063] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3190 : upsilonUpperTerm 100000000 3190 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3191 : upsilonUpperTerm 100000000 3191 = 100062696 := by
      rw [upsilonUpperTerm_of_factors _ _ [3191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3192 : upsilonUpperTerm 100000000 3192 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3193 : upsilonUpperTerm 100000000 3193 = 108758170 := by
      rw [upsilonUpperTerm_of_factors _ _ [31,103] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3194 : upsilonUpperTerm 100000000 3194 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3195 : upsilonUpperTerm 100000000 3195 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,71] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3196 : upsilonUpperTerm 100000000 3196 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3197 : upsilonUpperTerm 100000000 3197 = 110671937 := by
      rw [upsilonUpperTerm_of_factors _ _ [23,139] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3198 : upsilonUpperTerm 100000000 3198 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3199 : upsilonUpperTerm 100000000 3199 = 133918129 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,457] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3200 : upsilonUpperTerm 100000000 3200 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3168 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3168 1 = 100063132 := upsilonUpperBlock_step b0 h3169
    have b2 : upsilonUpperBlock 100000000 3168 2 = 100063132 := upsilonUpperBlock_step b1 h3170
    have b3 : upsilonUpperBlock 100000000 3168 3 = 370285355 := upsilonUpperBlock_step b2 h3171
    have b4 : upsilonUpperBlock 100000000 3168 4 = 370285355 := upsilonUpperBlock_step b3 h3172
    have b5 : upsilonUpperBlock 100000000 3168 5 = 482735155 := upsilonUpperBlock_step b4 h3173
    have b6 : upsilonUpperBlock 100000000 3168 6 = 482735155 := upsilonUpperBlock_step b5 h3174
    have b7 : upsilonUpperBlock 100000000 3168 7 = 482735155 := upsilonUpperBlock_step b6 h3175
    have b8 : upsilonUpperBlock 100000000 3168 8 = 482735155 := upsilonUpperBlock_step b7 h3176
    have b9 : upsilonUpperBlock 100000000 3168 9 = 482735155 := upsilonUpperBlock_step b8 h3177
    have b10 : upsilonUpperBlock 100000000 3168 10 = 482735155 := upsilonUpperBlock_step b9 h3178
    have b11 : upsilonUpperBlock 100000000 3168 11 = 482735155 := upsilonUpperBlock_step b10 h3179
    have b12 : upsilonUpperBlock 100000000 3168 12 = 482735155 := upsilonUpperBlock_step b11 h3180
    have b13 : upsilonUpperBlock 100000000 3168 13 = 582798049 := upsilonUpperBlock_step b12 h3181
    have b14 : upsilonUpperBlock 100000000 3168 14 = 582798049 := upsilonUpperBlock_step b13 h3182
    have b15 : upsilonUpperBlock 100000000 3168 15 = 783175408 := upsilonUpperBlock_step b14 h3183
    have b16 : upsilonUpperBlock 100000000 3168 16 = 783175408 := upsilonUpperBlock_step b15 h3184
    have b17 : upsilonUpperBlock 100000000 3168 17 = 783175408 := upsilonUpperBlock_step b16 h3185
    have b18 : upsilonUpperBlock 100000000 3168 18 = 783175408 := upsilonUpperBlock_step b17 h3186
    have b19 : upsilonUpperBlock 100000000 3168 19 = 883238183 := upsilonUpperBlock_step b18 h3187
    have b20 : upsilonUpperBlock 100000000 3168 20 = 883238183 := upsilonUpperBlock_step b19 h3188
    have b21 : upsilonUpperBlock 100000000 3168 21 = 1083614831 := upsilonUpperBlock_step b20 h3189
    have b22 : upsilonUpperBlock 100000000 3168 22 = 1083614831 := upsilonUpperBlock_step b21 h3190
    have b23 : upsilonUpperBlock 100000000 3168 23 = 1183677527 := upsilonUpperBlock_step b22 h3191
    have b24 : upsilonUpperBlock 100000000 3168 24 = 1183677527 := upsilonUpperBlock_step b23 h3192
    have b25 : upsilonUpperBlock 100000000 3168 25 = 1292435697 := upsilonUpperBlock_step b24 h3193
    have b26 : upsilonUpperBlock 100000000 3168 26 = 1292435697 := upsilonUpperBlock_step b25 h3194
    have b27 : upsilonUpperBlock 100000000 3168 27 = 1292435697 := upsilonUpperBlock_step b26 h3195
    have b28 : upsilonUpperBlock 100000000 3168 28 = 1292435697 := upsilonUpperBlock_step b27 h3196
    have b29 : upsilonUpperBlock 100000000 3168 29 = 1403107634 := upsilonUpperBlock_step b28 h3197
    have b30 : upsilonUpperBlock 100000000 3168 30 = 1403107634 := upsilonUpperBlock_step b29 h3198
    have b31 : upsilonUpperBlock 100000000 3168 31 = 1537025763 := upsilonUpperBlock_step b30 h3199
    have b32 : upsilonUpperBlock 100000000 3168 32 = 1537025763 := upsilonUpperBlock_step b31 h3200
    exact b32
  ·
    have h3201 : upsilonUpperTerm 100000000 3201 = 245000001 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,11,97] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3202 : upsilonUpperTerm 100000000 3202 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3203 : upsilonUpperTerm 100000000 3203 = 100062461 := by
      rw [upsilonUpperTerm_of_factors _ _ [3203] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3204 : upsilonUpperTerm 100000000 3204 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3205 : upsilonUpperTerm 100000000 3205 = 150468751 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,641] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3206 : upsilonUpperTerm 100000000 3206 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3207 : upsilonUpperTerm 100000000 3207 = 200374532 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1069] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3208 : upsilonUpperTerm 100000000 3208 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3209 : upsilonUpperTerm 100000000 3209 = 100062345 := by
      rw [upsilonUpperTerm_of_factors _ _ [3209] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3210 : upsilonUpperTerm 100000000 3210 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3211 : upsilonUpperTerm 100000000 3211 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,13,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3212 : upsilonUpperTerm 100000000 3212 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3213 : upsilonUpperTerm 100000000 3213 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,7,17] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3214 : upsilonUpperTerm 100000000 3214 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3215 : upsilonUpperTerm 100000000 3215 = 150467290 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,643] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3216 : upsilonUpperTerm 100000000 3216 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3217 : upsilonUpperTerm 100000000 3217 = 100062190 := by
      rw [upsilonUpperTerm_of_factors _ _ [3217] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3218 : upsilonUpperTerm 100000000 3218 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3219 : upsilonUpperTerm 100000000 3219 = 226190477 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,29,37] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3220 : upsilonUpperTerm 100000000 3220 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3221 : upsilonUpperTerm 100000000 3221 = 100062112 := by
      rw [upsilonUpperTerm_of_factors _ _ [3221] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3222 : upsilonUpperTerm 100000000 3222 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3223 : upsilonUpperTerm 100000000 3223 = 120821918 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,293] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3224 : upsilonUpperTerm 100000000 3224 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3225 : upsilonUpperTerm 100000000 3225 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,5,43] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3226 : upsilonUpperTerm 100000000 3226 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3227 : upsilonUpperTerm 100000000 3227 = 133913044 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,461] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3228 : upsilonUpperTerm 100000000 3228 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3229 : upsilonUpperTerm 100000000 3229 = 100061958 := by
      rw [upsilonUpperTerm_of_factors _ _ [3229] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3230 : upsilonUpperTerm 100000000 3230 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3231 : upsilonUpperTerm 100000000 3231 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,359] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3232 : upsilonUpperTerm 100000000 3232 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3200 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3200 1 = 245000001 := upsilonUpperBlock_step b0 h3201
    have b2 : upsilonUpperBlock 100000000 3200 2 = 245000001 := upsilonUpperBlock_step b1 h3202
    have b3 : upsilonUpperBlock 100000000 3200 3 = 345062462 := upsilonUpperBlock_step b2 h3203
    have b4 : upsilonUpperBlock 100000000 3200 4 = 345062462 := upsilonUpperBlock_step b3 h3204
    have b5 : upsilonUpperBlock 100000000 3200 5 = 495531213 := upsilonUpperBlock_step b4 h3205
    have b6 : upsilonUpperBlock 100000000 3200 6 = 495531213 := upsilonUpperBlock_step b5 h3206
    have b7 : upsilonUpperBlock 100000000 3200 7 = 695905745 := upsilonUpperBlock_step b6 h3207
    have b8 : upsilonUpperBlock 100000000 3200 8 = 695905745 := upsilonUpperBlock_step b7 h3208
    have b9 : upsilonUpperBlock 100000000 3200 9 = 795968090 := upsilonUpperBlock_step b8 h3209
    have b10 : upsilonUpperBlock 100000000 3200 10 = 795968090 := upsilonUpperBlock_step b9 h3210
    have b11 : upsilonUpperBlock 100000000 3200 11 = 795968090 := upsilonUpperBlock_step b10 h3211
    have b12 : upsilonUpperBlock 100000000 3200 12 = 795968090 := upsilonUpperBlock_step b11 h3212
    have b13 : upsilonUpperBlock 100000000 3200 13 = 795968090 := upsilonUpperBlock_step b12 h3213
    have b14 : upsilonUpperBlock 100000000 3200 14 = 795968090 := upsilonUpperBlock_step b13 h3214
    have b15 : upsilonUpperBlock 100000000 3200 15 = 946435380 := upsilonUpperBlock_step b14 h3215
    have b16 : upsilonUpperBlock 100000000 3200 16 = 946435380 := upsilonUpperBlock_step b15 h3216
    have b17 : upsilonUpperBlock 100000000 3200 17 = 1046497570 := upsilonUpperBlock_step b16 h3217
    have b18 : upsilonUpperBlock 100000000 3200 18 = 1046497570 := upsilonUpperBlock_step b17 h3218
    have b19 : upsilonUpperBlock 100000000 3200 19 = 1272688047 := upsilonUpperBlock_step b18 h3219
    have b20 : upsilonUpperBlock 100000000 3200 20 = 1272688047 := upsilonUpperBlock_step b19 h3220
    have b21 : upsilonUpperBlock 100000000 3200 21 = 1372750159 := upsilonUpperBlock_step b20 h3221
    have b22 : upsilonUpperBlock 100000000 3200 22 = 1372750159 := upsilonUpperBlock_step b21 h3222
    have b23 : upsilonUpperBlock 100000000 3200 23 = 1493572077 := upsilonUpperBlock_step b22 h3223
    have b24 : upsilonUpperBlock 100000000 3200 24 = 1493572077 := upsilonUpperBlock_step b23 h3224
    have b25 : upsilonUpperBlock 100000000 3200 25 = 1493572077 := upsilonUpperBlock_step b24 h3225
    have b26 : upsilonUpperBlock 100000000 3200 26 = 1493572077 := upsilonUpperBlock_step b25 h3226
    have b27 : upsilonUpperBlock 100000000 3200 27 = 1627485121 := upsilonUpperBlock_step b26 h3227
    have b28 : upsilonUpperBlock 100000000 3200 28 = 1627485121 := upsilonUpperBlock_step b27 h3228
    have b29 : upsilonUpperBlock 100000000 3200 29 = 1727547079 := upsilonUpperBlock_step b28 h3229
    have b30 : upsilonUpperBlock 100000000 3200 30 = 1727547079 := upsilonUpperBlock_step b29 h3230
    have b31 : upsilonUpperBlock 100000000 3200 31 = 1727547079 := upsilonUpperBlock_step b30 h3231
    have b32 : upsilonUpperBlock 100000000 3200 32 = 1727547079 := upsilonUpperBlock_step b31 h3232
    exact b32
  ·
    have h3233 : upsilonUpperTerm 100000000 3233 = 107307693 := by
      rw [upsilonUpperTerm_of_factors _ _ [53,61] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3234 : upsilonUpperTerm 100000000 3234 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3235 : upsilonUpperTerm 100000000 3235 = 150464397 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,647] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3236 : upsilonUpperTerm 100000000 3236 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3237 : upsilonUpperTerm 100000000 3237 = 239024391 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,13,83] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3238 : upsilonUpperTerm 100000000 3238 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3239 : upsilonUpperTerm 100000000 3239 = 107692308 := by
      rw [upsilonUpperTerm_of_factors _ _ [41,79] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3240 : upsilonUpperTerm 100000000 3240 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3241 : upsilonUpperTerm 100000000 3241 = 133910534 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,463] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3242 : upsilonUpperTerm 100000000 3242 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3243 : upsilonUpperTerm 100000000 3243 = 227667985 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,23,47] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3244 : upsilonUpperTerm 100000000 3244 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3245 : upsilonUpperTerm 100000000 3245 = 186206897 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,11,59] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3246 : upsilonUpperTerm 100000000 3246 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3247 : upsilonUpperTerm 100000000 3247 = 113684211 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,191] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3248 : upsilonUpperTerm 100000000 3248 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3249 : upsilonUpperTerm 100000000 3249 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,19,19] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3250 : upsilonUpperTerm 100000000 3250 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3251 : upsilonUpperTerm 100000000 3251 = 100061539 := by
      rw [upsilonUpperTerm_of_factors _ _ [3251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3252 : upsilonUpperTerm 100000000 3252 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3253 : upsilonUpperTerm 100000000 3253 = 100061501 := by
      rw [upsilonUpperTerm_of_factors _ _ [3253] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3254 : upsilonUpperTerm 100000000 3254 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3255 : upsilonUpperTerm 100000000 3255 = 426666667 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,5,7,31] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3256 : upsilonUpperTerm 100000000 3256 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3257 : upsilonUpperTerm 100000000 3257 = 100061426 := by
      rw [upsilonUpperTerm_of_factors _ _ [3257] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3258 : upsilonUpperTerm 100000000 3258 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3259 : upsilonUpperTerm 100000000 3259 = 100061388 := by
      rw [upsilonUpperTerm_of_factors _ _ [3259] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3260 : upsilonUpperTerm 100000000 3260 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3261 : upsilonUpperTerm 100000000 3261 = 200368325 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1087] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3262 : upsilonUpperTerm 100000000 3262 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3263 : upsilonUpperTerm 100000000 3263 = 117600001 := by
      rw [upsilonUpperTerm_of_factors _ _ [13,251] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3264 : upsilonUpperTerm 100000000 3264 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3232 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3232 1 = 107307693 := upsilonUpperBlock_step b0 h3233
    have b2 : upsilonUpperBlock 100000000 3232 2 = 107307693 := upsilonUpperBlock_step b1 h3234
    have b3 : upsilonUpperBlock 100000000 3232 3 = 257772090 := upsilonUpperBlock_step b2 h3235
    have b4 : upsilonUpperBlock 100000000 3232 4 = 257772090 := upsilonUpperBlock_step b3 h3236
    have b5 : upsilonUpperBlock 100000000 3232 5 = 496796481 := upsilonUpperBlock_step b4 h3237
    have b6 : upsilonUpperBlock 100000000 3232 6 = 496796481 := upsilonUpperBlock_step b5 h3238
    have b7 : upsilonUpperBlock 100000000 3232 7 = 604488789 := upsilonUpperBlock_step b6 h3239
    have b8 : upsilonUpperBlock 100000000 3232 8 = 604488789 := upsilonUpperBlock_step b7 h3240
    have b9 : upsilonUpperBlock 100000000 3232 9 = 738399323 := upsilonUpperBlock_step b8 h3241
    have b10 : upsilonUpperBlock 100000000 3232 10 = 738399323 := upsilonUpperBlock_step b9 h3242
    have b11 : upsilonUpperBlock 100000000 3232 11 = 966067308 := upsilonUpperBlock_step b10 h3243
    have b12 : upsilonUpperBlock 100000000 3232 12 = 966067308 := upsilonUpperBlock_step b11 h3244
    have b13 : upsilonUpperBlock 100000000 3232 13 = 1152274205 := upsilonUpperBlock_step b12 h3245
    have b14 : upsilonUpperBlock 100000000 3232 14 = 1152274205 := upsilonUpperBlock_step b13 h3246
    have b15 : upsilonUpperBlock 100000000 3232 15 = 1265958416 := upsilonUpperBlock_step b14 h3247
    have b16 : upsilonUpperBlock 100000000 3232 16 = 1265958416 := upsilonUpperBlock_step b15 h3248
    have b17 : upsilonUpperBlock 100000000 3232 17 = 1265958416 := upsilonUpperBlock_step b16 h3249
    have b18 : upsilonUpperBlock 100000000 3232 18 = 1265958416 := upsilonUpperBlock_step b17 h3250
    have b19 : upsilonUpperBlock 100000000 3232 19 = 1366019955 := upsilonUpperBlock_step b18 h3251
    have b20 : upsilonUpperBlock 100000000 3232 20 = 1366019955 := upsilonUpperBlock_step b19 h3252
    have b21 : upsilonUpperBlock 100000000 3232 21 = 1466081456 := upsilonUpperBlock_step b20 h3253
    have b22 : upsilonUpperBlock 100000000 3232 22 = 1466081456 := upsilonUpperBlock_step b21 h3254
    have b23 : upsilonUpperBlock 100000000 3232 23 = 1892748123 := upsilonUpperBlock_step b22 h3255
    have b24 : upsilonUpperBlock 100000000 3232 24 = 1892748123 := upsilonUpperBlock_step b23 h3256
    have b25 : upsilonUpperBlock 100000000 3232 25 = 1992809549 := upsilonUpperBlock_step b24 h3257
    have b26 : upsilonUpperBlock 100000000 3232 26 = 1992809549 := upsilonUpperBlock_step b25 h3258
    have b27 : upsilonUpperBlock 100000000 3232 27 = 2092870937 := upsilonUpperBlock_step b26 h3259
    have b28 : upsilonUpperBlock 100000000 3232 28 = 2092870937 := upsilonUpperBlock_step b27 h3260
    have b29 : upsilonUpperBlock 100000000 3232 29 = 2293239262 := upsilonUpperBlock_step b28 h3261
    have b30 : upsilonUpperBlock 100000000 3232 30 = 2293239262 := upsilonUpperBlock_step b29 h3262
    have b31 : upsilonUpperBlock 100000000 3232 31 = 2410839263 := upsilonUpperBlock_step b30 h3263
    have b32 : upsilonUpperBlock 100000000 3232 32 = 2410839263 := upsilonUpperBlock_step b31 h3264
    exact b32
  ·
    have h3265 : upsilonUpperTerm 100000000 3265 = 150460123 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,653] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3266 : upsilonUpperTerm 100000000 3266 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3267 : upsilonUpperTerm 100000000 3267 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,3,11,11] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3268 : upsilonUpperTerm 100000000 3268 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3269 : upsilonUpperTerm 100000000 3269 = 133905580 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,467] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3270 : upsilonUpperTerm 100000000 3270 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3271 : upsilonUpperTerm 100000000 3271 = 100061163 := by
      rw [upsilonUpperTerm_of_factors _ _ [3271] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3272 : upsilonUpperTerm 100000000 3272 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3273 : upsilonUpperTerm 100000000 3273 = 200366973 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1091] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3274 : upsilonUpperTerm 100000000 3274 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3275 : upsilonUpperTerm 100000000 3275 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,5,131] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3276 : upsilonUpperTerm 100000000 3276 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3277 : upsilonUpperTerm 100000000 3277 = 109056123 := by
      rw [upsilonUpperTerm_of_factors _ _ [29,113] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3278 : upsilonUpperTerm 100000000 3278 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3279 : upsilonUpperTerm 100000000 3279 = 200366301 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1093] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3280 : upsilonUpperTerm 100000000 3280 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3281 : upsilonUpperTerm 100000000 3281 = 113671876 := by
      rw [upsilonUpperTerm_of_factors _ _ [17,193] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3282 : upsilonUpperTerm 100000000 3282 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3283 : upsilonUpperTerm 100000000 3283 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [7,7,67] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3284 : upsilonUpperTerm 100000000 3284 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3285 : upsilonUpperTerm 100000000 3285 = 0 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,3,5,73] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3286 : upsilonUpperTerm 100000000 3286 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3287 : upsilonUpperTerm 100000000 3287 = 112403101 := by
      rw [upsilonUpperTerm_of_factors _ _ [19,173] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3288 : upsilonUpperTerm 100000000 3288 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3289 : upsilonUpperTerm 100000000 3289 = 152727273 := by
      rw [upsilonUpperTerm_of_factors _ _ [11,13,23] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3290 : upsilonUpperTerm 100000000 3290 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3291 : upsilonUpperTerm 100000000 3291 = 200364964 := by
      rw [upsilonUpperTerm_of_factors _ _ [3,1097] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3292 : upsilonUpperTerm 100000000 3292 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3293 : upsilonUpperTerm 100000000 3293 = 107954546 := by
      rw [upsilonUpperTerm_of_factors _ _ [37,89] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3294 : upsilonUpperTerm 100000000 3294 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have h3295 : upsilonUpperTerm 100000000 3295 = 150455928 := by
      rw [upsilonUpperTerm_of_factors _ _ [5,659] (by norm_num) (by norm_num) (by norm_num)]
      norm_num [Nat.odd_iff]
    have h3296 : upsilonUpperTerm 100000000 3296 = 0 := by
      exact upsilonUpperTerm_of_not_odd _ _ (by norm_num [Nat.odd_iff])
    have b0 : upsilonUpperBlock 100000000 3264 0 = 0 := by rw [upsilonUpperBlock]
    have b1 : upsilonUpperBlock 100000000 3264 1 = 150460123 := upsilonUpperBlock_step b0 h3265
    have b2 : upsilonUpperBlock 100000000 3264 2 = 150460123 := upsilonUpperBlock_step b1 h3266
    have b3 : upsilonUpperBlock 100000000 3264 3 = 150460123 := upsilonUpperBlock_step b2 h3267
    have b4 : upsilonUpperBlock 100000000 3264 4 = 150460123 := upsilonUpperBlock_step b3 h3268
    have b5 : upsilonUpperBlock 100000000 3264 5 = 284365703 := upsilonUpperBlock_step b4 h3269
    have b6 : upsilonUpperBlock 100000000 3264 6 = 284365703 := upsilonUpperBlock_step b5 h3270
    have b7 : upsilonUpperBlock 100000000 3264 7 = 384426866 := upsilonUpperBlock_step b6 h3271
    have b8 : upsilonUpperBlock 100000000 3264 8 = 384426866 := upsilonUpperBlock_step b7 h3272
    have b9 : upsilonUpperBlock 100000000 3264 9 = 584793839 := upsilonUpperBlock_step b8 h3273
    have b10 : upsilonUpperBlock 100000000 3264 10 = 584793839 := upsilonUpperBlock_step b9 h3274
    have b11 : upsilonUpperBlock 100000000 3264 11 = 584793839 := upsilonUpperBlock_step b10 h3275
    have b12 : upsilonUpperBlock 100000000 3264 12 = 584793839 := upsilonUpperBlock_step b11 h3276
    have b13 : upsilonUpperBlock 100000000 3264 13 = 693849962 := upsilonUpperBlock_step b12 h3277
    have b14 : upsilonUpperBlock 100000000 3264 14 = 693849962 := upsilonUpperBlock_step b13 h3278
    have b15 : upsilonUpperBlock 100000000 3264 15 = 894216263 := upsilonUpperBlock_step b14 h3279
    have b16 : upsilonUpperBlock 100000000 3264 16 = 894216263 := upsilonUpperBlock_step b15 h3280
    have b17 : upsilonUpperBlock 100000000 3264 17 = 1007888139 := upsilonUpperBlock_step b16 h3281
    have b18 : upsilonUpperBlock 100000000 3264 18 = 1007888139 := upsilonUpperBlock_step b17 h3282
    have b19 : upsilonUpperBlock 100000000 3264 19 = 1007888139 := upsilonUpperBlock_step b18 h3283
    have b20 : upsilonUpperBlock 100000000 3264 20 = 1007888139 := upsilonUpperBlock_step b19 h3284
    have b21 : upsilonUpperBlock 100000000 3264 21 = 1007888139 := upsilonUpperBlock_step b20 h3285
    have b22 : upsilonUpperBlock 100000000 3264 22 = 1007888139 := upsilonUpperBlock_step b21 h3286
    have b23 : upsilonUpperBlock 100000000 3264 23 = 1120291240 := upsilonUpperBlock_step b22 h3287
    have b24 : upsilonUpperBlock 100000000 3264 24 = 1120291240 := upsilonUpperBlock_step b23 h3288
    have b25 : upsilonUpperBlock 100000000 3264 25 = 1273018513 := upsilonUpperBlock_step b24 h3289
    have b26 : upsilonUpperBlock 100000000 3264 26 = 1273018513 := upsilonUpperBlock_step b25 h3290
    have b27 : upsilonUpperBlock 100000000 3264 27 = 1473383477 := upsilonUpperBlock_step b26 h3291
    have b28 : upsilonUpperBlock 100000000 3264 28 = 1473383477 := upsilonUpperBlock_step b27 h3292
    have b29 : upsilonUpperBlock 100000000 3264 29 = 1581338023 := upsilonUpperBlock_step b28 h3293
    have b30 : upsilonUpperBlock 100000000 3264 30 = 1581338023 := upsilonUpperBlock_step b29 h3294
    have b31 : upsilonUpperBlock 100000000 3264 31 = 1731793951 := upsilonUpperBlock_step b30 h3295
    have b32 : upsilonUpperBlock 100000000 3264 32 = 1731793951 := upsilonUpperBlock_step b31 h3296
    exact b32

end Subcubic.UpsilonFinite
