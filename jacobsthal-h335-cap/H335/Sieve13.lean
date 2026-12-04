import H335.Sieve12


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_11_58 : Upper (oddPrimorial 11) 58 26 :=
  upper_step 10 31 58 26 0
    (by decide) prime_10 upper_10_58 lower_10_1

theorem upper_12_58 : Upper (oddPrimorial 12) 58 26 :=
  upper_step 11 37 58 26 0
    (by decide) prime_11 upper_11_58 lower_11_1

theorem upper_13_58 : Upper (oddPrimorial 13) 58 26 :=
  upper_step 12 41 58 26 0
    (by decide) prime_12 upper_12_58 lower_12_1

theorem upper_14_58 : Upper (oddPrimorial 14) 58 26 :=
  upper_step 13 43 58 26 0
    (by decide) prime_13 upper_13_58 lower_13_1

theorem upper_15_58 : Upper (oddPrimorial 15) 58 26 :=
  upper_step 14 47 58 26 0
    (by decide) prime_14 upper_14_58 lower_14_1

theorem upper_16_58 : Upper (oddPrimorial 16) 58 26 :=
  upper_step 15 53 58 26 0
    (by decide) prime_15 upper_15_58 lower_15_1

theorem upper_138_58 : Upper (oddPrimorial 138) 58 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 138 by decide)) upper_16_58

theorem lower_139_45831 : Lower (oddPrimorial 139) 45831 3305 :=
  lower_step 138 797 45831 3331 26
    (by decide) prime_138 lower_138_45831 upper_138_58

theorem upper_6_57 : Upper (oddPrimorial 6) 57 25 :=
  upper_base 57 25 wheel_upper_57

theorem upper_7_57 : Upper (oddPrimorial 7) 57 25 :=
  upper_step 6 17 57 25 0
    (by decide) prime_6 upper_6_57 lower_6_3

theorem upper_8_57 : Upper (oddPrimorial 8) 57 25 :=
  upper_step 7 19 57 25 0
    (by decide) prime_7 upper_7_57 lower_7_3

theorem upper_9_57 : Upper (oddPrimorial 9) 57 25 :=
  upper_step 8 23 57 25 0
    (by decide) prime_8 upper_8_57 lower_8_2

theorem lower_9_1 : Lower (oddPrimorial 9) 1 0 :=
  lower_trivial _ _

theorem upper_10_57 : Upper (oddPrimorial 10) 57 25 :=
  upper_step 9 29 57 25 0
    (by decide) prime_9 upper_9_57 lower_9_1

theorem upper_11_57 : Upper (oddPrimorial 11) 57 25 :=
  upper_step 10 31 57 25 0
    (by decide) prime_10 upper_10_57 lower_10_1

theorem upper_12_57 : Upper (oddPrimorial 12) 57 25 :=
  upper_step 11 37 57 25 0
    (by decide) prime_11 upper_11_57 lower_11_1

theorem upper_13_57 : Upper (oddPrimorial 13) 57 25 :=
  upper_step 12 41 57 25 0
    (by decide) prime_12 upper_12_57 lower_12_1

theorem upper_14_57 : Upper (oddPrimorial 14) 57 25 :=
  upper_step 13 43 57 25 0
    (by decide) prime_13 upper_13_57 lower_13_1

theorem upper_15_57 : Upper (oddPrimorial 15) 57 25 :=
  upper_step 14 47 57 25 0
    (by decide) prime_14 upper_14_57 lower_14_1

theorem upper_16_57 : Upper (oddPrimorial 16) 57 25 :=
  upper_step 15 53 57 25 0
    (by decide) prime_15 upper_15_57 lower_15_1

theorem upper_139_57 : Upper (oddPrimorial 139) 57 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 139 by decide)) upper_16_57

theorem lower_140_45831 : Lower (oddPrimorial 140) 45831 3280 :=
  lower_step 139 809 45831 3305 25
    (by decide) prime_139 lower_139_45831 upper_139_57

theorem upper_140_57 : Upper (oddPrimorial 140) 57 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 140 by decide)) upper_16_57

theorem lower_141_45831 : Lower (oddPrimorial 141) 45831 3255 :=
  lower_step 140 811 45831 3280 25
    (by decide) prime_140 lower_140_45831 upper_140_57

theorem upper_6_56 : Upper (oddPrimorial 6) 56 25 :=
  upper_base 56 25 wheel_upper_56

theorem upper_7_56 : Upper (oddPrimorial 7) 56 25 :=
  upper_step 6 17 56 25 0
    (by decide) prime_6 upper_6_56 lower_6_3

theorem lower_7_2 : Lower (oddPrimorial 7) 2 0 :=
  lower_trivial _ _

theorem upper_8_56 : Upper (oddPrimorial 8) 56 25 :=
  upper_step 7 19 56 25 0
    (by decide) prime_7 upper_7_56 lower_7_2

theorem upper_9_56 : Upper (oddPrimorial 9) 56 25 :=
  upper_step 8 23 56 25 0
    (by decide) prime_8 upper_8_56 lower_8_2

theorem upper_10_56 : Upper (oddPrimorial 10) 56 25 :=
  upper_step 9 29 56 25 0
    (by decide) prime_9 upper_9_56 lower_9_1

theorem upper_11_56 : Upper (oddPrimorial 11) 56 25 :=
  upper_step 10 31 56 25 0
    (by decide) prime_10 upper_10_56 lower_10_1

theorem upper_12_56 : Upper (oddPrimorial 12) 56 25 :=
  upper_step 11 37 56 25 0
    (by decide) prime_11 upper_11_56 lower_11_1

theorem upper_13_56 : Upper (oddPrimorial 13) 56 25 :=
  upper_step 12 41 56 25 0
    (by decide) prime_12 upper_12_56 lower_12_1

theorem upper_14_56 : Upper (oddPrimorial 14) 56 25 :=
  upper_step 13 43 56 25 0
    (by decide) prime_13 upper_13_56 lower_13_1

theorem upper_15_56 : Upper (oddPrimorial 15) 56 25 :=
  upper_step 14 47 56 25 0
    (by decide) prime_14 upper_14_56 lower_14_1

theorem upper_16_56 : Upper (oddPrimorial 16) 56 25 :=
  upper_step 15 53 56 25 0
    (by decide) prime_15 upper_15_56 lower_15_1

theorem upper_141_56 : Upper (oddPrimorial 141) 56 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 141 by decide)) upper_16_56

theorem lower_142_45831 : Lower (oddPrimorial 142) 45831 3230 :=
  lower_step 141 821 45831 3255 25
    (by decide) prime_141 lower_141_45831 upper_141_56

theorem upper_142_56 : Upper (oddPrimorial 142) 56 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 142 by decide)) upper_16_56

theorem lower_143_45831 : Lower (oddPrimorial 143) 45831 3205 :=
  lower_step 142 823 45831 3230 25
    (by decide) prime_142 lower_142_45831 upper_142_56

theorem upper_143_56 : Upper (oddPrimorial 143) 56 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 143 by decide)) upper_16_56

theorem lower_144_45831 : Lower (oddPrimorial 144) 45831 3180 :=
  lower_step 143 827 45831 3205 25
    (by decide) prime_143 lower_143_45831 upper_143_56

theorem upper_144_56 : Upper (oddPrimorial 144) 56 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 144 by decide)) upper_16_56

theorem lower_145_45831 : Lower (oddPrimorial 145) 45831 3155 :=
  lower_step 144 829 45831 3180 25
    (by decide) prime_144 lower_144_45831 upper_144_56

theorem upper_6_55 : Upper (oddPrimorial 6) 55 25 :=
  upper_base 55 25 wheel_upper_55

theorem upper_7_55 : Upper (oddPrimorial 7) 55 25 :=
  upper_step 6 17 55 25 0
    (by decide) prime_6 upper_6_55 lower_6_3

theorem upper_8_55 : Upper (oddPrimorial 8) 55 25 :=
  upper_step 7 19 55 25 0
    (by decide) prime_7 upper_7_55 lower_7_2

theorem upper_9_55 : Upper (oddPrimorial 9) 55 25 :=
  upper_step 8 23 55 25 0
    (by decide) prime_8 upper_8_55 lower_8_2

theorem upper_10_55 : Upper (oddPrimorial 10) 55 25 :=
  upper_step 9 29 55 25 0
    (by decide) prime_9 upper_9_55 lower_9_1

theorem upper_11_55 : Upper (oddPrimorial 11) 55 25 :=
  upper_step 10 31 55 25 0
    (by decide) prime_10 upper_10_55 lower_10_1

theorem upper_12_55 : Upper (oddPrimorial 12) 55 25 :=
  upper_step 11 37 55 25 0
    (by decide) prime_11 upper_11_55 lower_11_1

theorem upper_13_55 : Upper (oddPrimorial 13) 55 25 :=
  upper_step 12 41 55 25 0
    (by decide) prime_12 upper_12_55 lower_12_1

theorem upper_14_55 : Upper (oddPrimorial 14) 55 25 :=
  upper_step 13 43 55 25 0
    (by decide) prime_13 upper_13_55 lower_13_1

theorem upper_15_55 : Upper (oddPrimorial 15) 55 25 :=
  upper_step 14 47 55 25 0
    (by decide) prime_14 upper_14_55 lower_14_1

theorem upper_16_55 : Upper (oddPrimorial 16) 55 25 :=
  upper_step 15 53 55 25 0
    (by decide) prime_15 upper_15_55 lower_15_1

theorem upper_145_55 : Upper (oddPrimorial 145) 55 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 145 by decide)) upper_16_55

theorem lower_146_45831 : Lower (oddPrimorial 146) 45831 3130 :=
  lower_step 145 839 45831 3155 25
    (by decide) prime_145 lower_145_45831 upper_145_55

theorem upper_6_54 : Upper (oddPrimorial 6) 54 24 :=
  upper_base 54 24 wheel_upper_54

theorem upper_7_54 : Upper (oddPrimorial 7) 54 24 :=
  upper_step 6 17 54 24 0
    (by decide) prime_6 upper_6_54 lower_6_3

theorem upper_8_54 : Upper (oddPrimorial 8) 54 24 :=
  upper_step 7 19 54 24 0
    (by decide) prime_7 upper_7_54 lower_7_2

theorem upper_9_54 : Upper (oddPrimorial 9) 54 24 :=
  upper_step 8 23 54 24 0
    (by decide) prime_8 upper_8_54 lower_8_2

theorem upper_10_54 : Upper (oddPrimorial 10) 54 24 :=
  upper_step 9 29 54 24 0
    (by decide) prime_9 upper_9_54 lower_9_1

theorem upper_11_54 : Upper (oddPrimorial 11) 54 24 :=
  upper_step 10 31 54 24 0
    (by decide) prime_10 upper_10_54 lower_10_1

theorem upper_12_54 : Upper (oddPrimorial 12) 54 24 :=
  upper_step 11 37 54 24 0
    (by decide) prime_11 upper_11_54 lower_11_1

theorem upper_13_54 : Upper (oddPrimorial 13) 54 24 :=
  upper_step 12 41 54 24 0
    (by decide) prime_12 upper_12_54 lower_12_1

theorem upper_14_54 : Upper (oddPrimorial 14) 54 24 :=
  upper_step 13 43 54 24 0
    (by decide) prime_13 upper_13_54 lower_13_1

theorem upper_15_54 : Upper (oddPrimorial 15) 54 24 :=
  upper_step 14 47 54 24 0
    (by decide) prime_14 upper_14_54 lower_14_1

theorem upper_16_54 : Upper (oddPrimorial 16) 54 24 :=
  upper_step 15 53 54 24 0
    (by decide) prime_15 upper_15_54 lower_15_1

theorem upper_146_54 : Upper (oddPrimorial 146) 54 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 146 by decide)) upper_16_54

theorem lower_147_45831 : Lower (oddPrimorial 147) 45831 3106 :=
  lower_step 146 853 45831 3130 24
    (by decide) prime_146 lower_146_45831 upper_146_54

theorem upper_147_54 : Upper (oddPrimorial 147) 54 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 147 by decide)) upper_16_54

theorem lower_148_45831 : Lower (oddPrimorial 148) 45831 3082 :=
  lower_step 147 857 45831 3106 24
    (by decide) prime_147 lower_147_45831 upper_147_54

theorem upper_148_54 : Upper (oddPrimorial 148) 54 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 148 by decide)) upper_16_54

theorem lower_149_45831 : Lower (oddPrimorial 149) 45831 3058 :=
  lower_step 148 859 45831 3082 24
    (by decide) prime_148 lower_148_45831 upper_148_54

theorem upper_149_54 : Upper (oddPrimorial 149) 54 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 149 by decide)) upper_16_54

theorem lower_150_45831 : Lower (oddPrimorial 150) 45831 3034 :=
  lower_step 149 863 45831 3058 24
    (by decide) prime_149 lower_149_45831 upper_149_54

theorem upper_6_53 : Upper (oddPrimorial 6) 53 24 :=
  upper_base 53 24 wheel_upper_53

theorem upper_7_53 : Upper (oddPrimorial 7) 53 24 :=
  upper_step 6 17 53 24 0
    (by decide) prime_6 upper_6_53 lower_6_3

theorem upper_8_53 : Upper (oddPrimorial 8) 53 24 :=
  upper_step 7 19 53 24 0
    (by decide) prime_7 upper_7_53 lower_7_2

theorem upper_9_53 : Upper (oddPrimorial 9) 53 24 :=
  upper_step 8 23 53 24 0
    (by decide) prime_8 upper_8_53 lower_8_2

theorem upper_10_53 : Upper (oddPrimorial 10) 53 24 :=
  upper_step 9 29 53 24 0
    (by decide) prime_9 upper_9_53 lower_9_1

theorem upper_11_53 : Upper (oddPrimorial 11) 53 24 :=
  upper_step 10 31 53 24 0
    (by decide) prime_10 upper_10_53 lower_10_1

theorem upper_12_53 : Upper (oddPrimorial 12) 53 24 :=
  upper_step 11 37 53 24 0
    (by decide) prime_11 upper_11_53 lower_11_1

theorem upper_13_53 : Upper (oddPrimorial 13) 53 24 :=
  upper_step 12 41 53 24 0
    (by decide) prime_12 upper_12_53 lower_12_1

theorem upper_14_53 : Upper (oddPrimorial 14) 53 24 :=
  upper_step 13 43 53 24 0
    (by decide) prime_13 upper_13_53 lower_13_1

theorem upper_15_53 : Upper (oddPrimorial 15) 53 24 :=
  upper_step 14 47 53 24 0
    (by decide) prime_14 upper_14_53 lower_14_1

theorem upper_16_53 : Upper (oddPrimorial 16) 53 24 :=
  upper_step 15 53 53 24 0
    (by decide) prime_15 upper_15_53 lower_15_1

theorem upper_150_53 : Upper (oddPrimorial 150) 53 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 150 by decide)) upper_16_53

theorem lower_151_45831 : Lower (oddPrimorial 151) 45831 3010 :=
  lower_step 150 877 45831 3034 24
    (by decide) prime_150 lower_150_45831 upper_150_53

theorem upper_151_53 : Upper (oddPrimorial 151) 53 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 151 by decide)) upper_16_53

theorem lower_152_45831 : Lower (oddPrimorial 152) 45831 2986 :=
  lower_step 151 881 45831 3010 24
    (by decide) prime_151 lower_151_45831 upper_151_53

theorem upper_6_52 : Upper (oddPrimorial 6) 52 24 :=
  upper_base 52 24 wheel_upper_52

theorem upper_7_52 : Upper (oddPrimorial 7) 52 24 :=
  upper_step 6 17 52 24 0
    (by decide) prime_6 upper_6_52 lower_6_3

theorem upper_8_52 : Upper (oddPrimorial 8) 52 24 :=
  upper_step 7 19 52 24 0
    (by decide) prime_7 upper_7_52 lower_7_2

theorem upper_9_52 : Upper (oddPrimorial 9) 52 24 :=
  upper_step 8 23 52 24 0
    (by decide) prime_8 upper_8_52 lower_8_2

theorem upper_10_52 : Upper (oddPrimorial 10) 52 24 :=
  upper_step 9 29 52 24 0
    (by decide) prime_9 upper_9_52 lower_9_1

theorem upper_11_52 : Upper (oddPrimorial 11) 52 24 :=
  upper_step 10 31 52 24 0
    (by decide) prime_10 upper_10_52 lower_10_1

theorem upper_12_52 : Upper (oddPrimorial 12) 52 24 :=
  upper_step 11 37 52 24 0
    (by decide) prime_11 upper_11_52 lower_11_1

theorem upper_13_52 : Upper (oddPrimorial 13) 52 24 :=
  upper_step 12 41 52 24 0
    (by decide) prime_12 upper_12_52 lower_12_1

theorem upper_14_52 : Upper (oddPrimorial 14) 52 24 :=
  upper_step 13 43 52 24 0
    (by decide) prime_13 upper_13_52 lower_13_1

theorem upper_15_52 : Upper (oddPrimorial 15) 52 24 :=
  upper_step 14 47 52 24 0
    (by decide) prime_14 upper_14_52 lower_14_1

theorem upper_152_52 : Upper (oddPrimorial 152) 52 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 152 by decide)) upper_15_52

theorem lower_153_45831 : Lower (oddPrimorial 153) 45831 2962 :=
  lower_step 152 883 45831 2986 24
    (by decide) prime_152 lower_152_45831 upper_152_52

theorem upper_153_52 : Upper (oddPrimorial 153) 52 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 153 by decide)) upper_15_52

theorem lower_154_45831 : Lower (oddPrimorial 154) 45831 2938 :=
  lower_step 153 887 45831 2962 24
    (by decide) prime_153 lower_153_45831 upper_153_52

theorem upper_6_51 : Upper (oddPrimorial 6) 51 24 :=
  upper_base 51 24 wheel_upper_51

theorem upper_7_51 : Upper (oddPrimorial 7) 51 24 :=
  upper_step 6 17 51 24 0
    (by decide) prime_6 upper_6_51 lower_6_3

theorem upper_8_51 : Upper (oddPrimorial 8) 51 24 :=
  upper_step 7 19 51 24 0
    (by decide) prime_7 upper_7_51 lower_7_2

theorem upper_9_51 : Upper (oddPrimorial 9) 51 24 :=
  upper_step 8 23 51 24 0
    (by decide) prime_8 upper_8_51 lower_8_2

theorem upper_10_51 : Upper (oddPrimorial 10) 51 24 :=
  upper_step 9 29 51 24 0
    (by decide) prime_9 upper_9_51 lower_9_1

theorem upper_11_51 : Upper (oddPrimorial 11) 51 24 :=
  upper_step 10 31 51 24 0
    (by decide) prime_10 upper_10_51 lower_10_1

theorem upper_12_51 : Upper (oddPrimorial 12) 51 24 :=
  upper_step 11 37 51 24 0
    (by decide) prime_11 upper_11_51 lower_11_1

theorem upper_13_51 : Upper (oddPrimorial 13) 51 24 :=
  upper_step 12 41 51 24 0
    (by decide) prime_12 upper_12_51 lower_12_1

theorem upper_14_51 : Upper (oddPrimorial 14) 51 24 :=
  upper_step 13 43 51 24 0
    (by decide) prime_13 upper_13_51 lower_13_1

theorem upper_15_51 : Upper (oddPrimorial 15) 51 24 :=
  upper_step 14 47 51 24 0
    (by decide) prime_14 upper_14_51 lower_14_1

theorem upper_154_51 : Upper (oddPrimorial 154) 51 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 154 by decide)) upper_15_51

theorem lower_155_45831 : Lower (oddPrimorial 155) 45831 2914 :=
  lower_step 154 907 45831 2938 24
    (by decide) prime_154 lower_154_45831 upper_154_51

theorem upper_155_51 : Upper (oddPrimorial 155) 51 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 155 by decide)) upper_15_51

theorem lower_156_45831 : Lower (oddPrimorial 156) 45831 2890 :=
  lower_step 155 911 45831 2914 24
    (by decide) prime_155 lower_155_45831 upper_155_51

theorem upper_6_50 : Upper (oddPrimorial 6) 50 24 :=
  upper_base 50 24 wheel_upper_50

theorem lower_6_2 : Lower (oddPrimorial 6) 2 0 :=
  lower_trivial _ _

theorem upper_7_50 : Upper (oddPrimorial 7) 50 24 :=
  upper_step 6 17 50 24 0
    (by decide) prime_6 upper_6_50 lower_6_2

theorem upper_8_50 : Upper (oddPrimorial 8) 50 24 :=
  upper_step 7 19 50 24 0
    (by decide) prime_7 upper_7_50 lower_7_2

theorem upper_9_50 : Upper (oddPrimorial 9) 50 24 :=
  upper_step 8 23 50 24 0
    (by decide) prime_8 upper_8_50 lower_8_2

theorem upper_10_50 : Upper (oddPrimorial 10) 50 24 :=
  upper_step 9 29 50 24 0
    (by decide) prime_9 upper_9_50 lower_9_1

theorem upper_11_50 : Upper (oddPrimorial 11) 50 24 :=
  upper_step 10 31 50 24 0
    (by decide) prime_10 upper_10_50 lower_10_1

theorem upper_12_50 : Upper (oddPrimorial 12) 50 24 :=
  upper_step 11 37 50 24 0
    (by decide) prime_11 upper_11_50 lower_11_1

theorem upper_13_50 : Upper (oddPrimorial 13) 50 24 :=
  upper_step 12 41 50 24 0
    (by decide) prime_12 upper_12_50 lower_12_1

theorem upper_14_50 : Upper (oddPrimorial 14) 50 24 :=
  upper_step 13 43 50 24 0
    (by decide) prime_13 upper_13_50 lower_13_1

theorem upper_15_50 : Upper (oddPrimorial 15) 50 24 :=
  upper_step 14 47 50 24 0
    (by decide) prime_14 upper_14_50 lower_14_1

theorem upper_156_50 : Upper (oddPrimorial 156) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 156 by decide)) upper_15_50

theorem lower_157_45831 : Lower (oddPrimorial 157) 45831 2866 :=
  lower_step 156 919 45831 2890 24
    (by decide) prime_156 lower_156_45831 upper_156_50

theorem upper_157_50 : Upper (oddPrimorial 157) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 157 by decide)) upper_15_50

theorem lower_158_45831 : Lower (oddPrimorial 158) 45831 2842 :=
  lower_step 157 929 45831 2866 24
    (by decide) prime_157 lower_157_45831 upper_157_50

theorem upper_6_49 : Upper (oddPrimorial 6) 49 24 :=
  upper_base 49 24 wheel_upper_49

theorem upper_7_49 : Upper (oddPrimorial 7) 49 24 :=
  upper_step 6 17 49 24 0
    (by decide) prime_6 upper_6_49 lower_6_2

theorem upper_8_49 : Upper (oddPrimorial 8) 49 24 :=
  upper_step 7 19 49 24 0
    (by decide) prime_7 upper_7_49 lower_7_2

theorem upper_9_49 : Upper (oddPrimorial 9) 49 24 :=
  upper_step 8 23 49 24 0
    (by decide) prime_8 upper_8_49 lower_8_2

theorem upper_10_49 : Upper (oddPrimorial 10) 49 24 :=
  upper_step 9 29 49 24 0
    (by decide) prime_9 upper_9_49 lower_9_1

theorem upper_11_49 : Upper (oddPrimorial 11) 49 24 :=
  upper_step 10 31 49 24 0
    (by decide) prime_10 upper_10_49 lower_10_1

theorem upper_12_49 : Upper (oddPrimorial 12) 49 24 :=
  upper_step 11 37 49 24 0
    (by decide) prime_11 upper_11_49 lower_11_1

theorem upper_13_49 : Upper (oddPrimorial 13) 49 24 :=
  upper_step 12 41 49 24 0
    (by decide) prime_12 upper_12_49 lower_12_1

theorem upper_14_49 : Upper (oddPrimorial 14) 49 24 :=
  upper_step 13 43 49 24 0
    (by decide) prime_13 upper_13_49 lower_13_1

theorem upper_15_49 : Upper (oddPrimorial 15) 49 24 :=
  upper_step 14 47 49 24 0
    (by decide) prime_14 upper_14_49 lower_14_1

theorem upper_158_49 : Upper (oddPrimorial 158) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 158 by decide)) upper_15_49

theorem lower_159_45831 : Lower (oddPrimorial 159) 45831 2818 :=
  lower_step 158 937 45831 2842 24
    (by decide) prime_158 lower_158_45831 upper_158_49

theorem upper_159_49 : Upper (oddPrimorial 159) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 159 by decide)) upper_15_49

theorem lower_160_45831 : Lower (oddPrimorial 160) 45831 2794 :=
  lower_step 159 941 45831 2818 24
    (by decide) prime_159 lower_159_45831 upper_159_49

theorem upper_160_49 : Upper (oddPrimorial 160) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 160 by decide)) upper_15_49

theorem lower_161_45831 : Lower (oddPrimorial 161) 45831 2770 :=
  lower_step 160 947 45831 2794 24
    (by decide) prime_160 lower_160_45831 upper_160_49

theorem upper_161_49 : Upper (oddPrimorial 161) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 161 by decide)) upper_15_49

theorem lower_162_45831 : Lower (oddPrimorial 162) 45831 2746 :=
  lower_step 161 953 45831 2770 24
    (by decide) prime_161 lower_161_45831 upper_161_49

theorem upper_6_48 : Upper (oddPrimorial 6) 48 23 :=
  upper_base 48 23 wheel_upper_48

theorem upper_7_48 : Upper (oddPrimorial 7) 48 23 :=
  upper_step 6 17 48 23 0
    (by decide) prime_6 upper_6_48 lower_6_2

theorem upper_8_48 : Upper (oddPrimorial 8) 48 23 :=
  upper_step 7 19 48 23 0
    (by decide) prime_7 upper_7_48 lower_7_2

theorem upper_9_48 : Upper (oddPrimorial 9) 48 23 :=
  upper_step 8 23 48 23 0
    (by decide) prime_8 upper_8_48 lower_8_2

theorem upper_10_48 : Upper (oddPrimorial 10) 48 23 :=
  upper_step 9 29 48 23 0
    (by decide) prime_9 upper_9_48 lower_9_1

theorem upper_11_48 : Upper (oddPrimorial 11) 48 23 :=
  upper_step 10 31 48 23 0
    (by decide) prime_10 upper_10_48 lower_10_1

theorem upper_12_48 : Upper (oddPrimorial 12) 48 23 :=
  upper_step 11 37 48 23 0
    (by decide) prime_11 upper_11_48 lower_11_1

theorem upper_13_48 : Upper (oddPrimorial 13) 48 23 :=
  upper_step 12 41 48 23 0
    (by decide) prime_12 upper_12_48 lower_12_1

theorem upper_14_48 : Upper (oddPrimorial 14) 48 23 :=
  upper_step 13 43 48 23 0
    (by decide) prime_13 upper_13_48 lower_13_1

theorem upper_15_48 : Upper (oddPrimorial 15) 48 23 :=
  upper_step 14 47 48 23 0
    (by decide) prime_14 upper_14_48 lower_14_1

theorem upper_162_48 : Upper (oddPrimorial 162) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 162 by decide)) upper_15_48

theorem lower_163_45831 : Lower (oddPrimorial 163) 45831 2723 :=
  lower_step 162 967 45831 2746 23
    (by decide) prime_162 lower_162_45831 upper_162_48

theorem upper_163_48 : Upper (oddPrimorial 163) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 163 by decide)) upper_15_48

theorem lower_164_45831 : Lower (oddPrimorial 164) 45831 2700 :=
  lower_step 163 971 45831 2723 23
    (by decide) prime_163 lower_163_45831 upper_163_48

theorem upper_6_47 : Upper (oddPrimorial 6) 47 23 :=
  upper_base 47 23 wheel_upper_47

theorem upper_7_47 : Upper (oddPrimorial 7) 47 23 :=
  upper_step 6 17 47 23 0
    (by decide) prime_6 upper_6_47 lower_6_2

theorem upper_8_47 : Upper (oddPrimorial 8) 47 23 :=
  upper_step 7 19 47 23 0
    (by decide) prime_7 upper_7_47 lower_7_2

theorem upper_9_47 : Upper (oddPrimorial 9) 47 23 :=
  upper_step 8 23 47 23 0
    (by decide) prime_8 upper_8_47 lower_8_2

theorem upper_10_47 : Upper (oddPrimorial 10) 47 23 :=
  upper_step 9 29 47 23 0
    (by decide) prime_9 upper_9_47 lower_9_1

theorem upper_11_47 : Upper (oddPrimorial 11) 47 23 :=
  upper_step 10 31 47 23 0
    (by decide) prime_10 upper_10_47 lower_10_1

theorem upper_12_47 : Upper (oddPrimorial 12) 47 23 :=
  upper_step 11 37 47 23 0
    (by decide) prime_11 upper_11_47 lower_11_1

theorem upper_13_47 : Upper (oddPrimorial 13) 47 23 :=
  upper_step 12 41 47 23 0
    (by decide) prime_12 upper_12_47 lower_12_1

theorem upper_14_47 : Upper (oddPrimorial 14) 47 23 :=
  upper_step 13 43 47 23 0
    (by decide) prime_13 upper_13_47 lower_13_1

theorem upper_15_47 : Upper (oddPrimorial 15) 47 23 :=
  upper_step 14 47 47 23 0
    (by decide) prime_14 upper_14_47 lower_14_1

theorem upper_164_47 : Upper (oddPrimorial 164) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 164 by decide)) upper_15_47

theorem lower_165_45831 : Lower (oddPrimorial 165) 45831 2677 :=
  lower_step 164 977 45831 2700 23
    (by decide) prime_164 lower_164_45831 upper_164_47

theorem upper_165_47 : Upper (oddPrimorial 165) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 165 by decide)) upper_15_47

theorem lower_166_45831 : Lower (oddPrimorial 166) 45831 2654 :=
  lower_step 165 983 45831 2677 23
    (by decide) prime_165 lower_165_45831 upper_165_47

theorem upper_166_47 : Upper (oddPrimorial 166) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 166 by decide)) upper_15_47

theorem lower_167_45831 : Lower (oddPrimorial 167) 45831 2631 :=
  lower_step 166 991 45831 2654 23
    (by decide) prime_166 lower_166_45831 upper_166_47

theorem upper_6_46 : Upper (oddPrimorial 6) 46 22 :=
  upper_base 46 22 wheel_upper_46

theorem upper_7_46 : Upper (oddPrimorial 7) 46 22 :=
  upper_step 6 17 46 22 0
    (by decide) prime_6 upper_6_46 lower_6_2

theorem upper_8_46 : Upper (oddPrimorial 8) 46 22 :=
  upper_step 7 19 46 22 0
    (by decide) prime_7 upper_7_46 lower_7_2

theorem upper_9_46 : Upper (oddPrimorial 9) 46 22 :=
  upper_step 8 23 46 22 0
    (by decide) prime_8 upper_8_46 lower_8_2

theorem upper_10_46 : Upper (oddPrimorial 10) 46 22 :=
  upper_step 9 29 46 22 0
    (by decide) prime_9 upper_9_46 lower_9_1

theorem upper_11_46 : Upper (oddPrimorial 11) 46 22 :=
  upper_step 10 31 46 22 0
    (by decide) prime_10 upper_10_46 lower_10_1

theorem upper_12_46 : Upper (oddPrimorial 12) 46 22 :=
  upper_step 11 37 46 22 0
    (by decide) prime_11 upper_11_46 lower_11_1

theorem upper_13_46 : Upper (oddPrimorial 13) 46 22 :=
  upper_step 12 41 46 22 0
    (by decide) prime_12 upper_12_46 lower_12_1

theorem upper_14_46 : Upper (oddPrimorial 14) 46 22 :=
  upper_step 13 43 46 22 0
    (by decide) prime_13 upper_13_46 lower_13_1

theorem upper_167_46 : Upper (oddPrimorial 167) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 167 by decide)) upper_14_46

theorem lower_168_45831 : Lower (oddPrimorial 168) 45831 2609 :=
  lower_step 167 997 45831 2631 22
    (by decide) prime_167 lower_167_45831 upper_167_46

theorem upper_168_46 : Upper (oddPrimorial 168) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 168 by decide)) upper_14_46

theorem lower_169_45831 : Lower (oddPrimorial 169) 45831 2587 :=
  lower_step 168 1009 45831 2609 22
    (by decide) prime_168 lower_168_45831 upper_168_46

theorem upper_169_46 : Upper (oddPrimorial 169) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 169 by decide)) upper_14_46

theorem lower_170_45831 : Lower (oddPrimorial 170) 45831 2565 :=
  lower_step 169 1013 45831 2587 22
    (by decide) prime_169 lower_169_45831 upper_169_46

theorem upper_6_45 : Upper (oddPrimorial 6) 45 21 :=
  upper_base 45 21 wheel_upper_45

theorem upper_7_45 : Upper (oddPrimorial 7) 45 21 :=
  upper_step 6 17 45 21 0
    (by decide) prime_6 upper_6_45 lower_6_2

theorem upper_8_45 : Upper (oddPrimorial 8) 45 21 :=
  upper_step 7 19 45 21 0
    (by decide) prime_7 upper_7_45 lower_7_2

theorem lower_8_1 : Lower (oddPrimorial 8) 1 0 :=
  lower_trivial _ _

theorem upper_9_45 : Upper (oddPrimorial 9) 45 21 :=
  upper_step 8 23 45 21 0
    (by decide) prime_8 upper_8_45 lower_8_1

theorem upper_10_45 : Upper (oddPrimorial 10) 45 21 :=
  upper_step 9 29 45 21 0
    (by decide) prime_9 upper_9_45 lower_9_1

theorem upper_11_45 : Upper (oddPrimorial 11) 45 21 :=
  upper_step 10 31 45 21 0
    (by decide) prime_10 upper_10_45 lower_10_1

theorem upper_12_45 : Upper (oddPrimorial 12) 45 21 :=
  upper_step 11 37 45 21 0
    (by decide) prime_11 upper_11_45 lower_11_1

theorem upper_13_45 : Upper (oddPrimorial 13) 45 21 :=
  upper_step 12 41 45 21 0
    (by decide) prime_12 upper_12_45 lower_12_1

theorem upper_14_45 : Upper (oddPrimorial 14) 45 21 :=
  upper_step 13 43 45 21 0
    (by decide) prime_13 upper_13_45 lower_13_1

theorem upper_170_45 : Upper (oddPrimorial 170) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 170 by decide)) upper_14_45

theorem lower_171_45831 : Lower (oddPrimorial 171) 45831 2544 :=
  lower_step 170 1019 45831 2565 21
    (by decide) prime_170 lower_170_45831 upper_170_45

theorem upper_171_45 : Upper (oddPrimorial 171) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 171 by decide)) upper_14_45

theorem lower_172_45831 : Lower (oddPrimorial 172) 45831 2523 :=
  lower_step 171 1021 45831 2544 21
    (by decide) prime_171 lower_171_45831 upper_171_45

theorem upper_172_45 : Upper (oddPrimorial 172) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 172 by decide)) upper_14_45

theorem lower_173_45831 : Lower (oddPrimorial 173) 45831 2502 :=
  lower_step 172 1031 45831 2523 21
    (by decide) prime_172 lower_172_45831 upper_172_45

theorem upper_173_45 : Upper (oddPrimorial 173) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 173 by decide)) upper_14_45

theorem lower_174_45831 : Lower (oddPrimorial 174) 45831 2481 :=
  lower_step 173 1033 45831 2502 21
    (by decide) prime_173 lower_173_45831 upper_173_45

theorem upper_174_45 : Upper (oddPrimorial 174) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 174 by decide)) upper_14_45

theorem lower_175_45831 : Lower (oddPrimorial 175) 45831 2460 :=
  lower_step 174 1039 45831 2481 21
    (by decide) prime_174 lower_174_45831 upper_174_45

theorem upper_6_44 : Upper (oddPrimorial 6) 44 21 :=
  upper_base 44 21 wheel_upper_44

theorem upper_7_44 : Upper (oddPrimorial 7) 44 21 :=
  upper_step 6 17 44 21 0
    (by decide) prime_6 upper_6_44 lower_6_2

theorem upper_8_44 : Upper (oddPrimorial 8) 44 21 :=
  upper_step 7 19 44 21 0
    (by decide) prime_7 upper_7_44 lower_7_2

theorem upper_9_44 : Upper (oddPrimorial 9) 44 21 :=
  upper_step 8 23 44 21 0
    (by decide) prime_8 upper_8_44 lower_8_1

theorem upper_10_44 : Upper (oddPrimorial 10) 44 21 :=
  upper_step 9 29 44 21 0
    (by decide) prime_9 upper_9_44 lower_9_1

theorem upper_11_44 : Upper (oddPrimorial 11) 44 21 :=
  upper_step 10 31 44 21 0
    (by decide) prime_10 upper_10_44 lower_10_1

theorem upper_12_44 : Upper (oddPrimorial 12) 44 21 :=
  upper_step 11 37 44 21 0
    (by decide) prime_11 upper_11_44 lower_11_1

theorem upper_13_44 : Upper (oddPrimorial 13) 44 21 :=
  upper_step 12 41 44 21 0
    (by decide) prime_12 upper_12_44 lower_12_1

theorem upper_14_44 : Upper (oddPrimorial 14) 44 21 :=
  upper_step 13 43 44 21 0
    (by decide) prime_13 upper_13_44 lower_13_1

theorem upper_175_44 : Upper (oddPrimorial 175) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 175 by decide)) upper_14_44

theorem lower_176_45831 : Lower (oddPrimorial 176) 45831 2439 :=
  lower_step 175 1049 45831 2460 21
    (by decide) prime_175 lower_175_45831 upper_175_44

theorem upper_176_44 : Upper (oddPrimorial 176) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 176 by decide)) upper_14_44

theorem lower_177_45831 : Lower (oddPrimorial 177) 45831 2418 :=
  lower_step 176 1051 45831 2439 21
    (by decide) prime_176 lower_176_45831 upper_176_44

theorem upper_177_44 : Upper (oddPrimorial 177) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 177 by decide)) upper_14_44

theorem lower_178_45831 : Lower (oddPrimorial 178) 45831 2397 :=
  lower_step 177 1061 45831 2418 21
    (by decide) prime_177 lower_177_45831 upper_177_44

theorem upper_178_44 : Upper (oddPrimorial 178) 44 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 178 by decide)) upper_14_44

theorem lower_179_45831 : Lower (oddPrimorial 179) 45831 2376 :=
  lower_step 178 1063 45831 2397 21
    (by decide) prime_178 lower_178_45831 upper_178_44

theorem upper_6_43 : Upper (oddPrimorial 6) 43 21 :=
  upper_base 43 21 wheel_upper_43

theorem upper_7_43 : Upper (oddPrimorial 7) 43 21 :=
  upper_step 6 17 43 21 0
    (by decide) prime_6 upper_6_43 lower_6_2

theorem upper_8_43 : Upper (oddPrimorial 8) 43 21 :=
  upper_step 7 19 43 21 0
    (by decide) prime_7 upper_7_43 lower_7_2

theorem upper_9_43 : Upper (oddPrimorial 9) 43 21 :=
  upper_step 8 23 43 21 0
    (by decide) prime_8 upper_8_43 lower_8_1

theorem upper_10_43 : Upper (oddPrimorial 10) 43 21 :=
  upper_step 9 29 43 21 0
    (by decide) prime_9 upper_9_43 lower_9_1

theorem upper_11_43 : Upper (oddPrimorial 11) 43 21 :=
  upper_step 10 31 43 21 0
    (by decide) prime_10 upper_10_43 lower_10_1

theorem upper_12_43 : Upper (oddPrimorial 12) 43 21 :=
  upper_step 11 37 43 21 0
    (by decide) prime_11 upper_11_43 lower_11_1

theorem upper_13_43 : Upper (oddPrimorial 13) 43 21 :=
  upper_step 12 41 43 21 0
    (by decide) prime_12 upper_12_43 lower_12_1

theorem upper_14_43 : Upper (oddPrimorial 14) 43 21 :=
  upper_step 13 43 43 21 0
    (by decide) prime_13 upper_13_43 lower_13_1

theorem upper_179_43 : Upper (oddPrimorial 179) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 179 by decide)) upper_14_43

theorem lower_180_45831 : Lower (oddPrimorial 180) 45831 2355 :=
  lower_step 179 1069 45831 2376 21
    (by decide) prime_179 lower_179_45831 upper_179_43

theorem upper_180_43 : Upper (oddPrimorial 180) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 180 by decide)) upper_14_43

theorem lower_181_45831 : Lower (oddPrimorial 181) 45831 2334 :=
  lower_step 180 1087 45831 2355 21
    (by decide) prime_180 lower_180_45831 upper_180_43

theorem upper_181_43 : Upper (oddPrimorial 181) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 181 by decide)) upper_14_43

theorem lower_182_45831 : Lower (oddPrimorial 182) 45831 2313 :=
  lower_step 181 1091 45831 2334 21
    (by decide) prime_181 lower_181_45831 upper_181_43

theorem upper_6_42 : Upper (oddPrimorial 6) 42 20 :=
  upper_base 42 20 wheel_upper_42

end JacobsthalH335
