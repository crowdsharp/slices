import H434.Rules
import H434.WheelLeaves


namespace JacobsthalH434
open JacobsthalFormal

theorem lower_6_86553 : Lower (oddPrimorial 6) 86553 33198 :=
  lower_base 86553 4398 wheel_lower_11478

theorem upper_6_5092 : Upper (oddPrimorial 6) 5092 1959 :=
  upper_base 5092 1959 wheel_upper_5092

theorem lower_7_86553 : Lower (oddPrimorial 7) 86553 31239 :=
  lower_step 6 17 86553 33198 1959
    (by decide) prime_6 lower_6_86553 upper_6_5092

theorem upper_6_4556 : Upper (oddPrimorial 6) 4556 1754 :=
  upper_base 4556 1754 wheel_upper_4556

theorem lower_6_268 : Lower (oddPrimorial 6) 268 97 :=
  lower_base 268 97 wheel_lower_268

theorem upper_7_4556 : Upper (oddPrimorial 7) 4556 1657 :=
  upper_step 6 17 4556 1754 97
    (by decide) prime_6 upper_6_4556 lower_6_268

theorem lower_8_86553 : Lower (oddPrimorial 8) 86553 29582 :=
  lower_step 7 19 86553 31239 1657
    (by decide) prime_7 lower_7_86553 upper_7_4556

theorem upper_6_3764 : Upper (oddPrimorial 6) 3764 1450 :=
  upper_base 3764 1450 wheel_upper_3764

theorem lower_6_221 : Lower (oddPrimorial 6) 221 78 :=
  lower_base 221 78 wheel_lower_221

theorem upper_7_3764 : Upper (oddPrimorial 7) 3764 1372 :=
  upper_step 6 17 3764 1450 78
    (by decide) prime_6 upper_6_3764 lower_6_221

theorem lower_6_198 : Lower (oddPrimorial 6) 198 71 :=
  lower_base 198 71 wheel_lower_198

theorem upper_6_12 : Upper (oddPrimorial 6) 12 7 :=
  upper_base 12 7 wheel_upper_12

theorem lower_7_198 : Lower (oddPrimorial 7) 198 64 :=
  lower_step 6 17 198 71 7
    (by decide) prime_6 lower_6_198 upper_6_12

theorem upper_8_3764 : Upper (oddPrimorial 8) 3764 1308 :=
  upper_step 7 19 3764 1372 64
    (by decide) prime_7 upper_7_3764 lower_7_198

theorem lower_9_86553 : Lower (oddPrimorial 9) 86553 28274 :=
  lower_step 8 23 86553 29582 1308
    (by decide) prime_8 lower_8_86553 upper_8_3764

theorem upper_6_2985 : Upper (oddPrimorial 6) 2985 1151 :=
  upper_base 2985 1151 wheel_upper_2985

theorem lower_6_175 : Lower (oddPrimorial 6) 175 62 :=
  lower_base 175 62 wheel_lower_175

theorem upper_7_2985 : Upper (oddPrimorial 7) 2985 1089 :=
  upper_step 6 17 2985 1151 62
    (by decide) prime_6 upper_6_2985 lower_6_175

theorem lower_6_157 : Lower (oddPrimorial 6) 157 55 :=
  lower_base 157 55 wheel_lower_157

theorem upper_6_10 : Upper (oddPrimorial 6) 10 6 :=
  upper_base 10 6 wheel_upper_10

theorem lower_7_157 : Lower (oddPrimorial 7) 157 49 :=
  lower_step 6 17 157 55 6
    (by decide) prime_6 lower_6_157 upper_6_10

theorem upper_8_2985 : Upper (oddPrimorial 8) 2985 1040 :=
  upper_step 7 19 2985 1089 49
    (by decide) prime_7 upper_7_2985 lower_7_157

theorem lower_6_129 : Lower (oddPrimorial 6) 129 44 :=
  lower_base 129 44 wheel_lower_129

theorem upper_6_8 : Upper (oddPrimorial 6) 8 5 :=
  upper_base 8 5 wheel_upper_8

theorem lower_7_129 : Lower (oddPrimorial 7) 129 39 :=
  lower_step 6 17 129 44 5
    (by decide) prime_6 lower_6_129 upper_6_8

theorem upper_6_7 : Upper (oddPrimorial 6) 7 5 :=
  upper_base 7 5 wheel_upper_7

theorem upper_7_7 : Upper (oddPrimorial 7) 7 5 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_7

theorem lower_8_129 : Lower (oddPrimorial 8) 129 34 :=
  lower_step 7 19 129 39 5
    (by decide) prime_7 lower_7_129 upper_7_7

theorem upper_9_2985 : Upper (oddPrimorial 9) 2985 1006 :=
  upper_step 8 23 2985 1040 34
    (by decide) prime_8 upper_8_2985 lower_8_129

theorem lower_10_86553 : Lower (oddPrimorial 10) 86553 27268 :=
  lower_step 9 29 86553 28274 1006
    (by decide) prime_9 lower_9_86553 upper_9_2985

theorem upper_6_2793 : Upper (oddPrimorial 6) 2793 1077 :=
  upper_base 2793 1077 wheel_upper_2793

theorem lower_6_164 : Lower (oddPrimorial 6) 164 59 :=
  lower_base 164 59 wheel_lower_164

theorem upper_7_2793 : Upper (oddPrimorial 7) 2793 1018 :=
  upper_step 6 17 2793 1077 59
    (by decide) prime_6 upper_6_2793 lower_6_164

theorem lower_6_147 : Lower (oddPrimorial 6) 147 52 :=
  lower_base 147 52 wheel_lower_147

theorem upper_6_9 : Upper (oddPrimorial 6) 9 6 :=
  upper_base 9 6 wheel_upper_9

theorem lower_7_147 : Lower (oddPrimorial 7) 147 46 :=
  lower_step 6 17 147 52 6
    (by decide) prime_6 lower_6_147 upper_6_9

theorem upper_8_2793 : Upper (oddPrimorial 8) 2793 972 :=
  upper_step 7 19 2793 1018 46
    (by decide) prime_7 upper_7_2793 lower_7_147

theorem lower_6_121 : Lower (oddPrimorial 6) 121 41 :=
  lower_base 121 41 wheel_lower_121

theorem lower_7_121 : Lower (oddPrimorial 7) 121 36 :=
  lower_step 6 17 121 41 5
    (by decide) prime_6 lower_6_121 upper_6_8

theorem lower_8_121 : Lower (oddPrimorial 8) 121 31 :=
  lower_step 7 19 121 36 5
    (by decide) prime_7 lower_7_121 upper_7_7

theorem upper_9_2793 : Upper (oddPrimorial 9) 2793 941 :=
  upper_step 8 23 2793 972 31
    (by decide) prime_8 upper_8_2793 lower_8_121

theorem lower_6_96 : Lower (oddPrimorial 6) 96 32 :=
  lower_base 96 32 wheel_lower_96

theorem upper_6_6 : Upper (oddPrimorial 6) 6 4 :=
  upper_base 6 4 wheel_upper_6

theorem lower_7_96 : Lower (oddPrimorial 7) 96 28 :=
  lower_step 6 17 96 32 4
    (by decide) prime_6 lower_6_96 upper_6_6

theorem upper_7_6 : Upper (oddPrimorial 7) 6 4 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_6

theorem lower_8_96 : Lower (oddPrimorial 8) 96 24 :=
  lower_step 7 19 96 28 4
    (by decide) prime_7 lower_7_96 upper_7_6

theorem upper_6_5 : Upper (oddPrimorial 6) 5 4 :=
  upper_base 5 4 wheel_upper_5

theorem upper_8_5 : Upper (oddPrimorial 8) 5 4 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_5

theorem lower_9_96 : Lower (oddPrimorial 9) 96 20 :=
  lower_step 8 23 96 24 4
    (by decide) prime_8 lower_8_96 upper_8_5

theorem upper_10_2793 : Upper (oddPrimorial 10) 2793 921 :=
  upper_step 9 29 2793 941 20
    (by decide) prime_9 upper_9_2793 lower_9_96

theorem lower_11_86553 : Lower (oddPrimorial 11) 86553 26347 :=
  lower_step 10 31 86553 27268 921
    (by decide) prime_10 lower_10_86553 upper_10_2793

theorem upper_6_2340 : Upper (oddPrimorial 6) 2340 903 :=
  upper_base 2340 903 wheel_upper_2340

theorem lower_6_137 : Lower (oddPrimorial 6) 137 47 :=
  lower_base 137 47 wheel_lower_137

theorem upper_7_2340 : Upper (oddPrimorial 7) 2340 856 :=
  upper_step 6 17 2340 903 47
    (by decide) prime_6 upper_6_2340 lower_6_137

theorem lower_6_123 : Lower (oddPrimorial 6) 123 42 :=
  lower_base 123 42 wheel_lower_123

theorem lower_7_123 : Lower (oddPrimorial 7) 123 37 :=
  lower_step 6 17 123 42 5
    (by decide) prime_6 lower_6_123 upper_6_8

theorem upper_8_2340 : Upper (oddPrimorial 8) 2340 819 :=
  upper_step 7 19 2340 856 37
    (by decide) prime_7 upper_7_2340 lower_7_123

theorem lower_6_101 : Lower (oddPrimorial 6) 101 34 :=
  lower_base 101 34 wheel_lower_101

theorem lower_7_101 : Lower (oddPrimorial 7) 101 30 :=
  lower_step 6 17 101 34 4
    (by decide) prime_6 lower_6_101 upper_6_6

theorem lower_8_101 : Lower (oddPrimorial 8) 101 26 :=
  lower_step 7 19 101 30 4
    (by decide) prime_7 lower_7_101 upper_7_6

theorem upper_9_2340 : Upper (oddPrimorial 9) 2340 793 :=
  upper_step 8 23 2340 819 26
    (by decide) prime_8 upper_8_2340 lower_8_101

theorem lower_6_80 : Lower (oddPrimorial 6) 80 25 :=
  lower_base 80 25 wheel_lower_80

theorem lower_7_80 : Lower (oddPrimorial 7) 80 21 :=
  lower_step 6 17 80 25 4
    (by decide) prime_6 lower_6_80 upper_6_5

theorem upper_7_5 : Upper (oddPrimorial 7) 5 4 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_5

theorem lower_8_80 : Lower (oddPrimorial 8) 80 17 :=
  lower_step 7 19 80 21 4
    (by decide) prime_7 lower_7_80 upper_7_5

theorem upper_6_4 : Upper (oddPrimorial 6) 4 3 :=
  upper_base 4 3 wheel_upper_4

theorem upper_8_4 : Upper (oddPrimorial 8) 4 3 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_4

theorem lower_9_80 : Lower (oddPrimorial 9) 80 14 :=
  lower_step 8 23 80 17 3
    (by decide) prime_8 lower_8_80 upper_8_4

theorem upper_10_2340 : Upper (oddPrimorial 10) 2340 779 :=
  upper_step 9 29 2340 793 14
    (by decide) prime_9 upper_9_2340 lower_9_80

theorem lower_6_75 : Lower (oddPrimorial 6) 75 25 :=
  lower_base 75 25 wheel_lower_75

theorem lower_7_75 : Lower (oddPrimorial 7) 75 21 :=
  lower_step 6 17 75 25 4
    (by decide) prime_6 lower_6_75 upper_6_5

theorem upper_7_4 : Upper (oddPrimorial 7) 4 3 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_4

theorem lower_8_75 : Lower (oddPrimorial 8) 75 18 :=
  lower_step 7 19 75 21 3
    (by decide) prime_7 lower_7_75 upper_7_4

theorem lower_9_75 : Lower (oddPrimorial 9) 75 15 :=
  lower_step 8 23 75 18 3
    (by decide) prime_8 lower_8_75 upper_8_4

theorem upper_6_3 : Upper (oddPrimorial 6) 3 2 :=
  upper_base 3 2 wheel_upper_3

theorem upper_9_3 : Upper (oddPrimorial 9) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 9 by decide)) upper_6_3

theorem lower_10_75 : Lower (oddPrimorial 10) 75 13 :=
  lower_step 9 29 75 15 2
    (by decide) prime_9 lower_9_75 upper_9_3

theorem upper_11_2340 : Upper (oddPrimorial 11) 2340 766 :=
  upper_step 10 31 2340 779 13
    (by decide) prime_10 upper_10_2340 lower_10_75

theorem lower_12_86553 : Lower (oddPrimorial 12) 86553 25581 :=
  lower_step 11 37 86553 26347 766
    (by decide) prime_11 lower_11_86553 upper_11_2340

theorem upper_6_2112 : Upper (oddPrimorial 6) 2112 815 :=
  upper_base 2112 815 wheel_upper_2112

theorem lower_6_124 : Lower (oddPrimorial 6) 124 42 :=
  lower_base 124 42 wheel_lower_124

theorem upper_7_2112 : Upper (oddPrimorial 7) 2112 773 :=
  upper_step 6 17 2112 815 42
    (by decide) prime_6 upper_6_2112 lower_6_124

theorem lower_6_111 : Lower (oddPrimorial 6) 111 37 :=
  lower_base 111 37 wheel_lower_111

theorem lower_7_111 : Lower (oddPrimorial 7) 111 32 :=
  lower_step 6 17 111 37 5
    (by decide) prime_6 lower_6_111 upper_6_7

theorem upper_8_2112 : Upper (oddPrimorial 8) 2112 741 :=
  upper_step 7 19 2112 773 32
    (by decide) prime_7 upper_7_2112 lower_7_111

theorem lower_6_91 : Lower (oddPrimorial 6) 91 30 :=
  lower_base 91 30 wheel_lower_91

theorem lower_7_91 : Lower (oddPrimorial 7) 91 26 :=
  lower_step 6 17 91 30 4
    (by decide) prime_6 lower_6_91 upper_6_6

theorem lower_8_91 : Lower (oddPrimorial 8) 91 22 :=
  lower_step 7 19 91 26 4
    (by decide) prime_7 lower_7_91 upper_7_5

theorem upper_9_2112 : Upper (oddPrimorial 9) 2112 719 :=
  upper_step 8 23 2112 741 22
    (by decide) prime_8 upper_8_2112 lower_8_91

theorem lower_6_72 : Lower (oddPrimorial 6) 72 23 :=
  lower_base 72 23 wheel_lower_72

theorem lower_7_72 : Lower (oddPrimorial 7) 72 19 :=
  lower_step 6 17 72 23 4
    (by decide) prime_6 lower_6_72 upper_6_5

theorem lower_8_72 : Lower (oddPrimorial 8) 72 16 :=
  lower_step 7 19 72 19 3
    (by decide) prime_7 lower_7_72 upper_7_4

theorem lower_9_72 : Lower (oddPrimorial 9) 72 13 :=
  lower_step 8 23 72 16 3
    (by decide) prime_8 lower_8_72 upper_8_4

theorem upper_10_2112 : Upper (oddPrimorial 10) 2112 706 :=
  upper_step 9 29 2112 719 13
    (by decide) prime_9 upper_9_2112 lower_9_72

theorem lower_6_68 : Lower (oddPrimorial 6) 68 21 :=
  lower_base 68 21 wheel_lower_68

theorem lower_7_68 : Lower (oddPrimorial 7) 68 18 :=
  lower_step 6 17 68 21 3
    (by decide) prime_6 lower_6_68 upper_6_4

theorem lower_8_68 : Lower (oddPrimorial 8) 68 15 :=
  lower_step 7 19 68 18 3
    (by decide) prime_7 lower_7_68 upper_7_4

theorem upper_8_3 : Upper (oddPrimorial 8) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_3

theorem lower_9_68 : Lower (oddPrimorial 9) 68 13 :=
  lower_step 8 23 68 15 2
    (by decide) prime_8 lower_8_68 upper_8_3

theorem lower_10_68 : Lower (oddPrimorial 10) 68 11 :=
  lower_step 9 29 68 13 2
    (by decide) prime_9 lower_9_68 upper_9_3

theorem upper_11_2112 : Upper (oddPrimorial 11) 2112 695 :=
  upper_step 10 31 2112 706 11
    (by decide) prime_10 upper_10_2112 lower_10_68

theorem lower_6_57 : Lower (oddPrimorial 6) 57 16 :=
  lower_base 57 16 wheel_lower_57

theorem lower_7_57 : Lower (oddPrimorial 7) 57 13 :=
  lower_step 6 17 57 16 3
    (by decide) prime_6 lower_6_57 upper_6_4

theorem upper_7_3 : Upper (oddPrimorial 7) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_3

theorem lower_8_57 : Lower (oddPrimorial 8) 57 11 :=
  lower_step 7 19 57 13 2
    (by decide) prime_7 lower_7_57 upper_7_3

theorem lower_9_57 : Lower (oddPrimorial 9) 57 9 :=
  lower_step 8 23 57 11 2
    (by decide) prime_8 lower_8_57 upper_8_3

theorem upper_6_2 : Upper (oddPrimorial 6) 2 2 :=
  upper_base 2 2 wheel_upper_2

theorem upper_9_2 : Upper (oddPrimorial 9) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 9 by decide)) upper_6_2

theorem lower_10_57 : Lower (oddPrimorial 10) 57 7 :=
  lower_step 9 29 57 9 2
    (by decide) prime_9 lower_9_57 upper_9_2

theorem upper_10_2 : Upper (oddPrimorial 10) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 10 by decide)) upper_6_2

theorem lower_11_57 : Lower (oddPrimorial 11) 57 5 :=
  lower_step 10 31 57 7 2
    (by decide) prime_10 lower_10_57 upper_10_2

theorem upper_12_2112 : Upper (oddPrimorial 12) 2112 690 :=
  upper_step 11 37 2112 695 5
    (by decide) prime_11 upper_11_2112 lower_11_57

theorem lower_13_86553 : Lower (oddPrimorial 13) 86553 24891 :=
  lower_step 12 41 86553 25581 690
    (by decide) prime_12 lower_12_86553 upper_12_2112

theorem upper_6_2013 : Upper (oddPrimorial 6) 2013 778 :=
  upper_base 2013 778 wheel_upper_2013

theorem lower_6_118 : Lower (oddPrimorial 6) 118 39 :=
  lower_base 118 39 wheel_lower_118

theorem upper_7_2013 : Upper (oddPrimorial 7) 2013 739 :=
  upper_step 6 17 2013 778 39
    (by decide) prime_6 upper_6_2013 lower_6_118

theorem lower_6_105 : Lower (oddPrimorial 6) 105 36 :=
  lower_base 105 36 wheel_lower_105

theorem lower_7_105 : Lower (oddPrimorial 7) 105 31 :=
  lower_step 6 17 105 36 5
    (by decide) prime_6 lower_6_105 upper_6_7

theorem upper_8_2013 : Upper (oddPrimorial 8) 2013 708 :=
  upper_step 7 19 2013 739 31
    (by decide) prime_7 upper_7_2013 lower_7_105

theorem lower_6_87 : Lower (oddPrimorial 6) 87 28 :=
  lower_base 87 28 wheel_lower_87

theorem lower_7_87 : Lower (oddPrimorial 7) 87 24 :=
  lower_step 6 17 87 28 4
    (by decide) prime_6 lower_6_87 upper_6_6

theorem lower_8_87 : Lower (oddPrimorial 8) 87 20 :=
  lower_step 7 19 87 24 4
    (by decide) prime_7 lower_7_87 upper_7_5

theorem upper_9_2013 : Upper (oddPrimorial 9) 2013 688 :=
  upper_step 8 23 2013 708 20
    (by decide) prime_8 upper_8_2013 lower_8_87

theorem lower_6_69 : Lower (oddPrimorial 6) 69 22 :=
  lower_base 69 22 wheel_lower_69

theorem lower_7_69 : Lower (oddPrimorial 7) 69 18 :=
  lower_step 6 17 69 22 4
    (by decide) prime_6 lower_6_69 upper_6_5

theorem lower_8_69 : Lower (oddPrimorial 8) 69 15 :=
  lower_step 7 19 69 18 3
    (by decide) prime_7 lower_7_69 upper_7_4

theorem lower_9_69 : Lower (oddPrimorial 9) 69 13 :=
  lower_step 8 23 69 15 2
    (by decide) prime_8 lower_8_69 upper_8_3

theorem upper_10_2013 : Upper (oddPrimorial 10) 2013 675 :=
  upper_step 9 29 2013 688 13
    (by decide) prime_9 upper_9_2013 lower_9_69

theorem lower_6_64 : Lower (oddPrimorial 6) 64 20 :=
  lower_base 64 20 wheel_lower_64

theorem lower_7_64 : Lower (oddPrimorial 7) 64 17 :=
  lower_step 6 17 64 20 3
    (by decide) prime_6 lower_6_64 upper_6_4

theorem lower_8_64 : Lower (oddPrimorial 8) 64 14 :=
  lower_step 7 19 64 17 3
    (by decide) prime_7 lower_7_64 upper_7_4

theorem lower_9_64 : Lower (oddPrimorial 9) 64 12 :=
  lower_step 8 23 64 14 2
    (by decide) prime_8 lower_8_64 upper_8_3

theorem lower_10_64 : Lower (oddPrimorial 10) 64 10 :=
  lower_step 9 29 64 12 2
    (by decide) prime_9 lower_9_64 upper_9_3

theorem upper_11_2013 : Upper (oddPrimorial 11) 2013 665 :=
  upper_step 10 31 2013 675 10
    (by decide) prime_10 upper_10_2013 lower_10_64

theorem lower_6_54 : Lower (oddPrimorial 6) 54 15 :=
  lower_base 54 15 wheel_lower_54

theorem lower_7_54 : Lower (oddPrimorial 7) 54 12 :=
  lower_step 6 17 54 15 3
    (by decide) prime_6 lower_6_54 upper_6_4

theorem lower_8_54 : Lower (oddPrimorial 8) 54 10 :=
  lower_step 7 19 54 12 2
    (by decide) prime_7 lower_7_54 upper_7_3

theorem lower_9_54 : Lower (oddPrimorial 9) 54 8 :=
  lower_step 8 23 54 10 2
    (by decide) prime_8 lower_8_54 upper_8_3

theorem lower_10_54 : Lower (oddPrimorial 10) 54 6 :=
  lower_step 9 29 54 8 2
    (by decide) prime_9 lower_9_54 upper_9_2

theorem lower_11_54 : Lower (oddPrimorial 11) 54 4 :=
  lower_step 10 31 54 6 2
    (by decide) prime_10 lower_10_54 upper_10_2

theorem upper_12_2013 : Upper (oddPrimorial 12) 2013 661 :=
  upper_step 11 37 2013 665 4
    (by decide) prime_11 upper_11_2013 lower_11_54

theorem lower_6_49 : Lower (oddPrimorial 6) 49 15 :=
  lower_base 49 15 wheel_lower_49

theorem lower_7_49 : Lower (oddPrimorial 7) 49 13 :=
  lower_step 6 17 49 15 2
    (by decide) prime_6 lower_6_49 upper_6_3

theorem lower_8_49 : Lower (oddPrimorial 8) 49 11 :=
  lower_step 7 19 49 13 2
    (by decide) prime_7 lower_7_49 upper_7_3

theorem lower_9_49 : Lower (oddPrimorial 9) 49 9 :=
  lower_step 8 23 49 11 2
    (by decide) prime_8 lower_8_49 upper_8_3

theorem lower_10_49 : Lower (oddPrimorial 10) 49 7 :=
  lower_step 9 29 49 9 2
    (by decide) prime_9 lower_9_49 upper_9_2

theorem lower_11_49 : Lower (oddPrimorial 11) 49 5 :=
  lower_step 10 31 49 7 2
    (by decide) prime_10 lower_10_49 upper_10_2

theorem upper_11_2 : Upper (oddPrimorial 11) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 11 by decide)) upper_6_2

theorem lower_12_49 : Lower (oddPrimorial 12) 49 3 :=
  lower_step 11 37 49 5 2
    (by decide) prime_11 lower_11_49 upper_11_2

theorem upper_13_2013 : Upper (oddPrimorial 13) 2013 658 :=
  upper_step 12 41 2013 661 3
    (by decide) prime_12 upper_12_2013 lower_12_49

theorem lower_14_86553 : Lower (oddPrimorial 14) 86553 24233 :=
  lower_step 13 43 86553 24891 658
    (by decide) prime_13 lower_13_86553 upper_13_2013

theorem upper_6_1842 : Upper (oddPrimorial 6) 1842 712 :=
  upper_base 1842 712 wheel_upper_1842

theorem lower_6_108 : Lower (oddPrimorial 6) 108 36 :=
  lower_base 108 36 wheel_lower_108

theorem upper_7_1842 : Upper (oddPrimorial 7) 1842 676 :=
  upper_step 6 17 1842 712 36
    (by decide) prime_6 upper_6_1842 lower_6_108

theorem upper_8_1842 : Upper (oddPrimorial 8) 1842 648 :=
  upper_step 7 19 1842 676 28
    (by decide) prime_7 upper_7_1842 lower_7_96

theorem upper_9_1842 : Upper (oddPrimorial 9) 1842 631 :=
  upper_step 8 23 1842 648 17
    (by decide) prime_8 upper_8_1842 lower_8_80

theorem lower_6_63 : Lower (oddPrimorial 6) 63 20 :=
  lower_base 63 20 wheel_lower_63

theorem lower_7_63 : Lower (oddPrimorial 7) 63 17 :=
  lower_step 6 17 63 20 3
    (by decide) prime_6 lower_6_63 upper_6_4

theorem lower_8_63 : Lower (oddPrimorial 8) 63 14 :=
  lower_step 7 19 63 17 3
    (by decide) prime_7 lower_7_63 upper_7_4

theorem lower_9_63 : Lower (oddPrimorial 9) 63 12 :=
  lower_step 8 23 63 14 2
    (by decide) prime_8 lower_8_63 upper_8_3

theorem upper_10_1842 : Upper (oddPrimorial 10) 1842 619 :=
  upper_step 9 29 1842 631 12
    (by decide) prime_9 upper_9_1842 lower_9_63

theorem lower_6_59 : Lower (oddPrimorial 6) 59 17 :=
  lower_base 59 17 wheel_lower_59

theorem lower_7_59 : Lower (oddPrimorial 7) 59 14 :=
  lower_step 6 17 59 17 3
    (by decide) prime_6 lower_6_59 upper_6_4

theorem lower_8_59 : Lower (oddPrimorial 8) 59 11 :=
  lower_step 7 19 59 14 3
    (by decide) prime_7 lower_7_59 upper_7_4

theorem lower_9_59 : Lower (oddPrimorial 9) 59 9 :=
  lower_step 8 23 59 11 2
    (by decide) prime_8 lower_8_59 upper_8_3

theorem lower_10_59 : Lower (oddPrimorial 10) 59 7 :=
  lower_step 9 29 59 9 2
    (by decide) prime_9 lower_9_59 upper_9_3

theorem upper_11_1842 : Upper (oddPrimorial 11) 1842 612 :=
  upper_step 10 31 1842 619 7
    (by decide) prime_10 upper_10_1842 lower_10_59

theorem upper_12_1842 : Upper (oddPrimorial 12) 1842 607 :=
  upper_step 11 37 1842 612 5
    (by decide) prime_11 upper_11_1842 lower_11_49

theorem lower_12_44 : Lower (oddPrimorial 12) 44 0 :=
  lower_trivial _ _

theorem upper_13_1842 : Upper (oddPrimorial 13) 1842 607 :=
  upper_step 12 41 1842 607 0
    (by decide) prime_12 upper_12_1842 lower_12_44

theorem lower_13_42 : Lower (oddPrimorial 13) 42 0 :=
  lower_trivial _ _

theorem upper_14_1842 : Upper (oddPrimorial 14) 1842 607 :=
  upper_step 13 43 1842 607 0
    (by decide) prime_13 upper_13_1842 lower_13_42

theorem lower_15_86553 : Lower (oddPrimorial 15) 86553 23626 :=
  lower_step 14 47 86553 24233 607
    (by decide) prime_14 lower_14_86553 upper_14_1842

theorem upper_6_1634 : Upper (oddPrimorial 6) 1634 633 :=
  upper_base 1634 633 wheel_upper_1634

theorem upper_7_1634 : Upper (oddPrimorial 7) 1634 601 :=
  upper_step 6 17 1634 633 32
    (by decide) prime_6 upper_6_1634 lower_6_96

theorem lower_6_86 : Lower (oddPrimorial 6) 86 27 :=
  lower_base 86 27 wheel_lower_86

theorem lower_7_86 : Lower (oddPrimorial 7) 86 23 :=
  lower_step 6 17 86 27 4
    (by decide) prime_6 lower_6_86 upper_6_6

theorem upper_8_1634 : Upper (oddPrimorial 8) 1634 578 :=
  upper_step 7 19 1634 601 23
    (by decide) prime_7 upper_7_1634 lower_7_86

theorem lower_6_71 : Lower (oddPrimorial 6) 71 23 :=
  lower_base 71 23 wheel_lower_71

theorem lower_7_71 : Lower (oddPrimorial 7) 71 19 :=
  lower_step 6 17 71 23 4
    (by decide) prime_6 lower_6_71 upper_6_5

theorem lower_8_71 : Lower (oddPrimorial 8) 71 16 :=
  lower_step 7 19 71 19 3
    (by decide) prime_7 lower_7_71 upper_7_4

theorem upper_9_1634 : Upper (oddPrimorial 9) 1634 562 :=
  upper_step 8 23 1634 578 16
    (by decide) prime_8 upper_8_1634 lower_8_71

theorem lower_6_56 : Lower (oddPrimorial 6) 56 16 :=
  lower_base 56 16 wheel_lower_56

theorem lower_7_56 : Lower (oddPrimorial 7) 56 13 :=
  lower_step 6 17 56 16 3
    (by decide) prime_6 lower_6_56 upper_6_4

theorem lower_8_56 : Lower (oddPrimorial 8) 56 11 :=
  lower_step 7 19 56 13 2
    (by decide) prime_7 lower_7_56 upper_7_3

theorem lower_9_56 : Lower (oddPrimorial 9) 56 9 :=
  lower_step 8 23 56 11 2
    (by decide) prime_8 lower_8_56 upper_8_3

theorem upper_10_1634 : Upper (oddPrimorial 10) 1634 553 :=
  upper_step 9 29 1634 562 9
    (by decide) prime_9 upper_9_1634 lower_9_56

theorem lower_6_52 : Lower (oddPrimorial 6) 52 15 :=
  lower_base 52 15 wheel_lower_52

theorem lower_7_52 : Lower (oddPrimorial 7) 52 12 :=
  lower_step 6 17 52 15 3
    (by decide) prime_6 lower_6_52 upper_6_4

theorem lower_8_52 : Lower (oddPrimorial 8) 52 10 :=
  lower_step 7 19 52 12 2
    (by decide) prime_7 lower_7_52 upper_7_3

theorem lower_9_52 : Lower (oddPrimorial 9) 52 8 :=
  lower_step 8 23 52 10 2
    (by decide) prime_8 lower_8_52 upper_8_3

theorem lower_10_52 : Lower (oddPrimorial 10) 52 6 :=
  lower_step 9 29 52 8 2
    (by decide) prime_9 lower_9_52 upper_9_2

theorem upper_11_1634 : Upper (oddPrimorial 11) 1634 547 :=
  upper_step 10 31 1634 553 6
    (by decide) prime_10 upper_10_1634 lower_10_52

theorem lower_6_44 : Lower (oddPrimorial 6) 44 12 :=
  lower_base 44 12 wheel_lower_44

theorem lower_7_44 : Lower (oddPrimorial 7) 44 10 :=
  lower_step 6 17 44 12 2
    (by decide) prime_6 lower_6_44 upper_6_3

theorem lower_8_44 : Lower (oddPrimorial 8) 44 8 :=
  lower_step 7 19 44 10 2
    (by decide) prime_7 lower_7_44 upper_7_3

theorem upper_8_2 : Upper (oddPrimorial 8) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_2

theorem lower_9_44 : Lower (oddPrimorial 9) 44 6 :=
  lower_step 8 23 44 8 2
    (by decide) prime_8 lower_8_44 upper_8_2

theorem lower_10_44 : Lower (oddPrimorial 10) 44 4 :=
  lower_step 9 29 44 6 2
    (by decide) prime_9 lower_9_44 upper_9_2

theorem lower_11_44 : Lower (oddPrimorial 11) 44 2 :=
  lower_step 10 31 44 4 2
    (by decide) prime_10 lower_10_44 upper_10_2

theorem upper_12_1634 : Upper (oddPrimorial 12) 1634 545 :=
  upper_step 11 37 1634 547 2
    (by decide) prime_11 upper_11_1634 lower_11_44

theorem lower_12_39 : Lower (oddPrimorial 12) 39 0 :=
  lower_trivial _ _

theorem upper_13_1634 : Upper (oddPrimorial 13) 1634 545 :=
  upper_step 12 41 1634 545 0
    (by decide) prime_12 upper_12_1634 lower_12_39

theorem lower_13_38 : Lower (oddPrimorial 13) 38 0 :=
  lower_trivial _ _

theorem upper_14_1634 : Upper (oddPrimorial 14) 1634 545 :=
  upper_step 13 43 1634 545 0
    (by decide) prime_13 upper_13_1634 lower_13_38

theorem lower_14_34 : Lower (oddPrimorial 14) 34 0 :=
  lower_trivial _ _

theorem upper_15_1634 : Upper (oddPrimorial 15) 1634 545 :=
  upper_step 14 47 1634 545 0
    (by decide) prime_14 upper_14_1634 lower_14_34

theorem lower_16_86553 : Lower (oddPrimorial 16) 86553 23081 :=
  lower_step 15 53 86553 23626 545
    (by decide) prime_15 lower_15_86553 upper_15_1634

theorem upper_6_1467 : Upper (oddPrimorial 6) 1467 568 :=
  upper_base 1467 568 wheel_upper_1467

theorem upper_7_1467 : Upper (oddPrimorial 7) 1467 541 :=
  upper_step 6 17 1467 568 27
    (by decide) prime_6 upper_6_1467 lower_6_86

theorem lower_6_77 : Lower (oddPrimorial 6) 77 25 :=
  lower_base 77 25 wheel_lower_77

theorem lower_7_77 : Lower (oddPrimorial 7) 77 21 :=
  lower_step 6 17 77 25 4
    (by decide) prime_6 lower_6_77 upper_6_5

theorem upper_8_1467 : Upper (oddPrimorial 8) 1467 520 :=
  upper_step 7 19 1467 541 21
    (by decide) prime_7 upper_7_1467 lower_7_77

theorem upper_9_1467 : Upper (oddPrimorial 9) 1467 506 :=
  upper_step 8 23 1467 520 14
    (by decide) prime_8 upper_8_1467 lower_8_63

theorem lower_6_50 : Lower (oddPrimorial 6) 50 15 :=
  lower_base 50 15 wheel_lower_50

theorem lower_7_50 : Lower (oddPrimorial 7) 50 13 :=
  lower_step 6 17 50 15 2
    (by decide) prime_6 lower_6_50 upper_6_3

theorem lower_8_50 : Lower (oddPrimorial 8) 50 11 :=
  lower_step 7 19 50 13 2
    (by decide) prime_7 lower_7_50 upper_7_3

theorem lower_9_50 : Lower (oddPrimorial 9) 50 9 :=
  lower_step 8 23 50 11 2
    (by decide) prime_8 lower_8_50 upper_8_3

theorem upper_10_1467 : Upper (oddPrimorial 10) 1467 497 :=
  upper_step 9 29 1467 506 9
    (by decide) prime_9 upper_9_1467 lower_9_50

theorem lower_6_47 : Lower (oddPrimorial 6) 47 14 :=
  lower_base 47 14 wheel_lower_47

theorem lower_7_47 : Lower (oddPrimorial 7) 47 12 :=
  lower_step 6 17 47 14 2
    (by decide) prime_6 lower_6_47 upper_6_3

theorem lower_8_47 : Lower (oddPrimorial 8) 47 10 :=
  lower_step 7 19 47 12 2
    (by decide) prime_7 lower_7_47 upper_7_3

theorem lower_9_47 : Lower (oddPrimorial 9) 47 8 :=
  lower_step 8 23 47 10 2
    (by decide) prime_8 lower_8_47 upper_8_3

theorem lower_10_47 : Lower (oddPrimorial 10) 47 6 :=
  lower_step 9 29 47 8 2
    (by decide) prime_9 lower_9_47 upper_9_2

theorem upper_11_1467 : Upper (oddPrimorial 11) 1467 491 :=
  upper_step 10 31 1467 497 6
    (by decide) prime_10 upper_10_1467 lower_10_47

theorem lower_6_39 : Lower (oddPrimorial 6) 39 12 :=
  lower_base 39 12 wheel_lower_39

theorem lower_7_39 : Lower (oddPrimorial 7) 39 10 :=
  lower_step 6 17 39 12 2
    (by decide) prime_6 lower_6_39 upper_6_3

theorem lower_8_39 : Lower (oddPrimorial 8) 39 8 :=
  lower_step 7 19 39 10 2
    (by decide) prime_7 lower_7_39 upper_7_3

theorem lower_9_39 : Lower (oddPrimorial 9) 39 6 :=
  lower_step 8 23 39 8 2
    (by decide) prime_8 lower_8_39 upper_8_2

theorem lower_10_39 : Lower (oddPrimorial 10) 39 4 :=
  lower_step 9 29 39 6 2
    (by decide) prime_9 lower_9_39 upper_9_2

theorem lower_11_39 : Lower (oddPrimorial 11) 39 2 :=
  lower_step 10 31 39 4 2
    (by decide) prime_10 lower_10_39 upper_10_2

theorem upper_12_1467 : Upper (oddPrimorial 12) 1467 489 :=
  upper_step 11 37 1467 491 2
    (by decide) prime_11 upper_11_1467 lower_11_39

theorem lower_12_35 : Lower (oddPrimorial 12) 35 0 :=
  lower_trivial _ _

theorem upper_13_1467 : Upper (oddPrimorial 13) 1467 489 :=
  upper_step 12 41 1467 489 0
    (by decide) prime_12 upper_12_1467 lower_12_35

theorem lower_13_34 : Lower (oddPrimorial 13) 34 0 :=
  lower_trivial _ _

theorem upper_14_1467 : Upper (oddPrimorial 14) 1467 489 :=
  upper_step 13 43 1467 489 0
    (by decide) prime_13 upper_13_1467 lower_13_34

theorem lower_14_31 : Lower (oddPrimorial 14) 31 0 :=
  lower_trivial _ _

theorem upper_15_1467 : Upper (oddPrimorial 15) 1467 489 :=
  upper_step 14 47 1467 489 0
    (by decide) prime_14 upper_14_1467 lower_14_31

theorem lower_15_27 : Lower (oddPrimorial 15) 27 0 :=
  lower_trivial _ _

theorem upper_16_1467 : Upper (oddPrimorial 16) 1467 489 :=
  upper_step 15 53 1467 489 0
    (by decide) prime_15 upper_15_1467 lower_15_27

theorem lower_17_86553 : Lower (oddPrimorial 17) 86553 22592 :=
  lower_step 16 59 86553 23081 489
    (by decide) prime_16 lower_16_86553 upper_16_1467

theorem upper_6_1419 : Upper (oddPrimorial 6) 1419 550 :=
  upper_base 1419 550 wheel_upper_1419

theorem lower_6_83 : Lower (oddPrimorial 6) 83 26 :=
  lower_base 83 26 wheel_lower_83

theorem upper_7_1419 : Upper (oddPrimorial 7) 1419 524 :=
  upper_step 6 17 1419 550 26
    (by decide) prime_6 upper_6_1419 lower_6_83

theorem lower_6_74 : Lower (oddPrimorial 6) 74 24 :=
  lower_base 74 24 wheel_lower_74

theorem lower_7_74 : Lower (oddPrimorial 7) 74 20 :=
  lower_step 6 17 74 24 4
    (by decide) prime_6 lower_6_74 upper_6_5

theorem upper_8_1419 : Upper (oddPrimorial 8) 1419 504 :=
  upper_step 7 19 1419 524 20
    (by decide) prime_7 upper_7_1419 lower_7_74

theorem lower_6_61 : Lower (oddPrimorial 6) 61 18 :=
  lower_base 61 18 wheel_lower_61

theorem lower_7_61 : Lower (oddPrimorial 7) 61 15 :=
  lower_step 6 17 61 18 3
    (by decide) prime_6 lower_6_61 upper_6_4

theorem lower_8_61 : Lower (oddPrimorial 8) 61 12 :=
  lower_step 7 19 61 15 3
    (by decide) prime_7 lower_7_61 upper_7_4

end JacobsthalH434
