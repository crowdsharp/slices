import H612.Sieve2_0
import H612.Sieve2_1
import H612.Sieve2_2
import H612.Sieve2_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_1339 : Upper (oddPrimorial 4) 1339 614 :=
  upper_base 1339 38 wheel_upper_79

theorem upper_5_1339 : Upper (oddPrimorial 5) 1339 560 :=
  upper_step 4 11 1339 614 54
    (by decide) prime_4 upper_4_1339 lower_4_121

theorem upper_6_1339 : Upper (oddPrimorial 6) 1339 520 :=
  upper_step 5 13 1339 560 40
    (by decide) prime_5 upper_5_1339 lower_5_103

theorem upper_7_1339 : Upper (oddPrimorial 7) 1339 495 :=
  upper_step 6 17 1339 520 25
    (by decide) prime_6 upper_6_1339 lower_6_78

theorem upper_8_1339 : Upper (oddPrimorial 8) 1339 478 :=
  upper_step 7 19 1339 495 17
    (by decide) prime_7 upper_7_1339 lower_7_70

theorem upper_9_1339 : Upper (oddPrimorial 9) 1339 467 :=
  upper_step 8 23 1339 478 11
    (by decide) prime_8 upper_8_1339 lower_8_58

theorem upper_10_1339 : Upper (oddPrimorial 10) 1339 461 :=
  upper_step 9 29 1339 467 6
    (by decide) prime_9 upper_9_1339 lower_9_46

theorem upper_11_1339 : Upper (oddPrimorial 11) 1339 457 :=
  upper_step 10 31 1339 461 4
    (by decide) prime_10 upper_10_1339 lower_10_43

theorem upper_12_1339 : Upper (oddPrimorial 12) 1339 457 :=
  upper_step 11 37 1339 457 0
    (by decide) prime_11 upper_11_1339 (lower_trivial (oddPrimorial 11) 36)

theorem upper_13_1339 : Upper (oddPrimorial 13) 1339 457 :=
  upper_step 12 41 1339 457 0
    (by decide) prime_12 upper_12_1339 (lower_trivial (oddPrimorial 12) 32)

theorem upper_14_1339 : Upper (oddPrimorial 14) 1339 457 :=
  upper_step 13 43 1339 457 0
    (by decide) prime_13 upper_13_1339 (lower_trivial (oddPrimorial 13) 31)

theorem upper_15_1339 : Upper (oddPrimorial 15) 1339 457 :=
  upper_step 14 47 1339 457 0
    (by decide) prime_14 upper_14_1339 (lower_trivial (oddPrimorial 14) 28)

theorem upper_16_1339 : Upper (oddPrimorial 16) 1339 457 :=
  upper_step 15 53 1339 457 0
    (by decide) prime_15 upper_15_1339 (lower_trivial (oddPrimorial 15) 25)

theorem upper_17_1339 : Upper (oddPrimorial 17) 1339 457 :=
  upper_step 16 59 1339 457 0
    (by decide) prime_16 upper_16_1339 (lower_trivial (oddPrimorial 16) 22)

theorem upper_18_1339 : Upper (oddPrimorial 18) 1339 457 :=
  upper_step 17 61 1339 457 0
    (by decide) prime_17 upper_17_1339 (lower_trivial (oddPrimorial 17) 21)

theorem upper_19_1339 : Upper (oddPrimorial 19) 1339 457 :=
  upper_step 18 67 1339 457 0
    (by decide) prime_18 upper_18_1339 (lower_trivial (oddPrimorial 18) 19)

theorem upper_20_1339 : Upper (oddPrimorial 20) 1339 457 :=
  upper_step 19 71 1339 457 0
    (by decide) prime_19 upper_19_1339 (lower_trivial (oddPrimorial 19) 18)

theorem upper_21_1339 : Upper (oddPrimorial 21) 1339 457 :=
  upper_step 20 73 1339 457 0
    (by decide) prime_20 upper_20_1339 (lower_trivial (oddPrimorial 20) 18)

theorem upper_22_1339 : Upper (oddPrimorial 22) 1339 457 :=
  upper_step 21 79 1339 457 0
    (by decide) prime_21 upper_21_1339 (lower_trivial (oddPrimorial 21) 16)

theorem upper_23_1339 : Upper (oddPrimorial 23) 1339 457 :=
  upper_step 22 83 1339 457 0
    (by decide) prime_22 upper_22_1339 (lower_trivial (oddPrimorial 22) 16)

theorem upper_24_1339 : Upper (oddPrimorial 24) 1339 457 :=
  upper_step 23 89 1339 457 0
    (by decide) prime_23 upper_23_1339 (lower_trivial (oddPrimorial 23) 15)

theorem upper_25_1339 : Upper (oddPrimorial 25) 1339 457 :=
  upper_step 24 97 1339 457 0
    (by decide) prime_24 upper_24_1339 (lower_trivial (oddPrimorial 24) 13)

theorem upper_26_1339 : Upper (oddPrimorial 26) 1339 457 :=
  upper_step 25 101 1339 457 0
    (by decide) prime_25 upper_25_1339 (lower_trivial (oddPrimorial 25) 13)

theorem upper_27_1339 : Upper (oddPrimorial 27) 1339 457 :=
  upper_step 26 103 1339 457 0
    (by decide) prime_26 upper_26_1339 (lower_trivial (oddPrimorial 26) 13)

theorem upper_28_1339 : Upper (oddPrimorial 28) 1339 457 :=
  upper_step 27 107 1339 457 0
    (by decide) prime_27 upper_27_1339 (lower_trivial (oddPrimorial 27) 12)

theorem upper_29_1339 : Upper (oddPrimorial 29) 1339 457 :=
  upper_step 28 109 1339 457 0
    (by decide) prime_28 upper_28_1339 (lower_trivial (oddPrimorial 28) 12)

theorem upper_30_1339 : Upper (oddPrimorial 30) 1339 457 :=
  upper_step 29 113 1339 457 0
    (by decide) prime_29 upper_29_1339 (lower_trivial (oddPrimorial 29) 11)

theorem upper_31_1339 : Upper (oddPrimorial 31) 1339 457 :=
  upper_step 30 127 1339 457 0
    (by decide) prime_30 upper_30_1339 (lower_trivial (oddPrimorial 30) 10)

theorem upper_32_1339 : Upper (oddPrimorial 32) 1339 457 :=
  upper_step 31 131 1339 457 0
    (by decide) prime_31 upper_31_1339 (lower_trivial (oddPrimorial 31) 10)

theorem upper_33_1339 : Upper (oddPrimorial 33) 1339 457 :=
  upper_step 32 137 1339 457 0
    (by decide) prime_32 upper_32_1339 (lower_trivial (oddPrimorial 32) 9)

theorem upper_34_1339 : Upper (oddPrimorial 34) 1339 457 :=
  upper_step 33 139 1339 457 0
    (by decide) prime_33 upper_33_1339 (lower_trivial (oddPrimorial 33) 9)

theorem upper_35_1339 : Upper (oddPrimorial 35) 1339 457 :=
  upper_step 34 149 1339 457 0
    (by decide) prime_34 upper_34_1339 (lower_trivial (oddPrimorial 34) 8)

theorem upper_36_1339 : Upper (oddPrimorial 36) 1339 457 :=
  upper_step 35 151 1339 457 0
    (by decide) prime_35 upper_35_1339 (lower_trivial (oddPrimorial 35) 8)

theorem upper_37_1339 : Upper (oddPrimorial 37) 1339 457 :=
  upper_step 36 157 1339 457 0
    (by decide) prime_36 upper_36_1339 (lower_trivial (oddPrimorial 36) 8)

theorem upper_38_1339 : Upper (oddPrimorial 38) 1339 457 :=
  upper_step 37 163 1339 457 0
    (by decide) prime_37 upper_37_1339 (lower_trivial (oddPrimorial 37) 8)

theorem upper_4_1707 : Upper (oddPrimorial 4) 1707 782 :=
  upper_base 1707 14 wheel_upper_27

theorem upper_5_1707 : Upper (oddPrimorial 5) 1707 713 :=
  upper_step 4 11 1707 782 69
    (by decide) prime_4 upper_4_1707 lower_4_155

theorem upper_6_1707 : Upper (oddPrimorial 6) 1707 662 :=
  upper_step 5 13 1707 713 51
    (by decide) prime_5 upper_5_1707 lower_5_131

theorem upper_7_1707 : Upper (oddPrimorial 7) 1707 629 :=
  upper_step 6 17 1707 662 33
    (by decide) prime_6 upper_6_1707 lower_6_100

theorem upper_8_1707 : Upper (oddPrimorial 8) 1707 605 :=
  upper_step 7 19 1707 629 24
    (by decide) prime_7 upper_7_1707 lower_7_89

theorem upper_9_1707 : Upper (oddPrimorial 9) 1707 589 :=
  upper_step 8 23 1707 605 16
    (by decide) prime_8 upper_8_1707 lower_8_74

theorem upper_10_1707 : Upper (oddPrimorial 10) 1707 580 :=
  upper_step 9 29 1707 589 9
    (by decide) prime_9 upper_9_1707 lower_9_58

theorem upper_11_1707 : Upper (oddPrimorial 11) 1707 574 :=
  upper_step 10 31 1707 580 6
    (by decide) prime_10 upper_10_1707 lower_10_55

theorem upper_12_1707 : Upper (oddPrimorial 12) 1707 572 :=
  upper_step 11 37 1707 574 2
    (by decide) prime_11 upper_11_1707 lower_11_46

theorem upper_13_1707 : Upper (oddPrimorial 13) 1707 572 :=
  upper_step 12 41 1707 572 0
    (by decide) prime_12 upper_12_1707 (lower_trivial (oddPrimorial 12) 41)

theorem upper_14_1707 : Upper (oddPrimorial 14) 1707 572 :=
  upper_step 13 43 1707 572 0
    (by decide) prime_13 upper_13_1707 (lower_trivial (oddPrimorial 13) 39)

theorem upper_15_1707 : Upper (oddPrimorial 15) 1707 572 :=
  upper_step 14 47 1707 572 0
    (by decide) prime_14 upper_14_1707 (lower_trivial (oddPrimorial 14) 36)

theorem upper_16_1707 : Upper (oddPrimorial 16) 1707 572 :=
  upper_step 15 53 1707 572 0
    (by decide) prime_15 upper_15_1707 (lower_trivial (oddPrimorial 15) 32)

theorem upper_17_1707 : Upper (oddPrimorial 17) 1707 572 :=
  upper_step 16 59 1707 572 0
    (by decide) prime_16 upper_16_1707 (lower_trivial (oddPrimorial 16) 28)

theorem upper_18_1707 : Upper (oddPrimorial 18) 1707 572 :=
  upper_step 17 61 1707 572 0
    (by decide) prime_17 upper_17_1707 (lower_trivial (oddPrimorial 17) 27)

theorem upper_19_1707 : Upper (oddPrimorial 19) 1707 572 :=
  upper_step 18 67 1707 572 0
    (by decide) prime_18 upper_18_1707 (lower_trivial (oddPrimorial 18) 25)

theorem upper_20_1707 : Upper (oddPrimorial 20) 1707 572 :=
  upper_step 19 71 1707 572 0
    (by decide) prime_19 upper_19_1707 (lower_trivial (oddPrimorial 19) 24)

theorem upper_21_1707 : Upper (oddPrimorial 21) 1707 572 :=
  upper_step 20 73 1707 572 0
    (by decide) prime_20 upper_20_1707 (lower_trivial (oddPrimorial 20) 23)

theorem upper_22_1707 : Upper (oddPrimorial 22) 1707 572 :=
  upper_step 21 79 1707 572 0
    (by decide) prime_21 upper_21_1707 (lower_trivial (oddPrimorial 21) 21)

theorem upper_23_1707 : Upper (oddPrimorial 23) 1707 572 :=
  upper_step 22 83 1707 572 0
    (by decide) prime_22 upper_22_1707 (lower_trivial (oddPrimorial 22) 20)

theorem upper_24_1707 : Upper (oddPrimorial 24) 1707 572 :=
  upper_step 23 89 1707 572 0
    (by decide) prime_23 upper_23_1707 (lower_trivial (oddPrimorial 23) 19)

theorem upper_25_1707 : Upper (oddPrimorial 25) 1707 572 :=
  upper_step 24 97 1707 572 0
    (by decide) prime_24 upper_24_1707 (lower_trivial (oddPrimorial 24) 17)

theorem upper_26_1707 : Upper (oddPrimorial 26) 1707 572 :=
  upper_step 25 101 1707 572 0
    (by decide) prime_25 upper_25_1707 (lower_trivial (oddPrimorial 25) 16)

theorem upper_27_1707 : Upper (oddPrimorial 27) 1707 572 :=
  upper_step 26 103 1707 572 0
    (by decide) prime_26 upper_26_1707 (lower_trivial (oddPrimorial 26) 16)

theorem upper_28_1707 : Upper (oddPrimorial 28) 1707 572 :=
  upper_step 27 107 1707 572 0
    (by decide) prime_27 upper_27_1707 (lower_trivial (oddPrimorial 27) 15)

theorem upper_29_1707 : Upper (oddPrimorial 29) 1707 572 :=
  upper_step 28 109 1707 572 0
    (by decide) prime_28 upper_28_1707 (lower_trivial (oddPrimorial 28) 15)

theorem upper_30_1707 : Upper (oddPrimorial 30) 1707 572 :=
  upper_step 29 113 1707 572 0
    (by decide) prime_29 upper_29_1707 (lower_trivial (oddPrimorial 29) 15)

theorem upper_31_1707 : Upper (oddPrimorial 31) 1707 572 :=
  upper_step 30 127 1707 572 0
    (by decide) prime_30 upper_30_1707 (lower_trivial (oddPrimorial 30) 13)

theorem upper_4_1761 : Upper (oddPrimorial 4) 1761 807 :=
  upper_base 1761 39 wheel_upper_81

theorem upper_5_1761 : Upper (oddPrimorial 5) 1761 736 :=
  upper_step 4 11 1761 807 71
    (by decide) prime_4 upper_4_1761 lower_4_160

theorem upper_6_1761 : Upper (oddPrimorial 6) 1761 683 :=
  upper_step 5 13 1761 736 53
    (by decide) prime_5 upper_5_1761 lower_5_135

theorem upper_7_1761 : Upper (oddPrimorial 7) 1761 648 :=
  upper_step 6 17 1761 683 35
    (by decide) prime_6 upper_6_1761 lower_6_103

theorem upper_8_1761 : Upper (oddPrimorial 8) 1761 622 :=
  upper_step 7 19 1761 648 26
    (by decide) prime_7 upper_7_1761 lower_7_92

theorem upper_9_1761 : Upper (oddPrimorial 9) 1761 605 :=
  upper_step 8 23 1761 622 17
    (by decide) prime_8 upper_8_1761 lower_8_76

theorem upper_10_1761 : Upper (oddPrimorial 10) 1761 595 :=
  upper_step 9 29 1761 605 10
    (by decide) prime_9 upper_9_1761 lower_9_60

theorem upper_11_1761 : Upper (oddPrimorial 11) 1761 588 :=
  upper_step 10 31 1761 595 7
    (by decide) prime_10 upper_10_1761 lower_10_56

theorem upper_12_1761 : Upper (oddPrimorial 12) 1761 585 :=
  upper_step 11 37 1761 588 3
    (by decide) prime_11 upper_11_1761 lower_11_47

theorem upper_13_1761 : Upper (oddPrimorial 13) 1761 585 :=
  upper_step 12 41 1761 585 0
    (by decide) prime_12 upper_12_1761 (lower_trivial (oddPrimorial 12) 42)

theorem upper_14_1761 : Upper (oddPrimorial 14) 1761 585 :=
  upper_step 13 43 1761 585 0
    (by decide) prime_13 upper_13_1761 (lower_trivial (oddPrimorial 13) 40)

theorem upper_15_1761 : Upper (oddPrimorial 15) 1761 585 :=
  upper_step 14 47 1761 585 0
    (by decide) prime_14 upper_14_1761 (lower_trivial (oddPrimorial 14) 37)

theorem upper_16_1761 : Upper (oddPrimorial 16) 1761 585 :=
  upper_step 15 53 1761 585 0
    (by decide) prime_15 upper_15_1761 (lower_trivial (oddPrimorial 15) 33)

theorem upper_17_1761 : Upper (oddPrimorial 17) 1761 585 :=
  upper_step 16 59 1761 585 0
    (by decide) prime_16 upper_16_1761 (lower_trivial (oddPrimorial 16) 29)

theorem upper_18_1761 : Upper (oddPrimorial 18) 1761 585 :=
  upper_step 17 61 1761 585 0
    (by decide) prime_17 upper_17_1761 (lower_trivial (oddPrimorial 17) 28)

theorem upper_19_1761 : Upper (oddPrimorial 19) 1761 585 :=
  upper_step 18 67 1761 585 0
    (by decide) prime_18 upper_18_1761 (lower_trivial (oddPrimorial 18) 26)

theorem upper_20_1761 : Upper (oddPrimorial 20) 1761 585 :=
  upper_step 19 71 1761 585 0
    (by decide) prime_19 upper_19_1761 (lower_trivial (oddPrimorial 19) 24)

theorem upper_21_1761 : Upper (oddPrimorial 21) 1761 585 :=
  upper_step 20 73 1761 585 0
    (by decide) prime_20 upper_20_1761 (lower_trivial (oddPrimorial 20) 24)

theorem upper_22_1761 : Upper (oddPrimorial 22) 1761 585 :=
  upper_step 21 79 1761 585 0
    (by decide) prime_21 upper_21_1761 (lower_trivial (oddPrimorial 21) 22)

theorem upper_23_1761 : Upper (oddPrimorial 23) 1761 585 :=
  upper_step 22 83 1761 585 0
    (by decide) prime_22 upper_22_1761 (lower_trivial (oddPrimorial 22) 21)

theorem upper_24_1761 : Upper (oddPrimorial 24) 1761 585 :=
  upper_step 23 89 1761 585 0
    (by decide) prime_23 upper_23_1761 (lower_trivial (oddPrimorial 23) 19)

theorem upper_25_1761 : Upper (oddPrimorial 25) 1761 585 :=
  upper_step 24 97 1761 585 0
    (by decide) prime_24 upper_24_1761 (lower_trivial (oddPrimorial 24) 18)

theorem upper_26_1761 : Upper (oddPrimorial 26) 1761 585 :=
  upper_step 25 101 1761 585 0
    (by decide) prime_25 upper_25_1761 (lower_trivial (oddPrimorial 25) 17)

theorem upper_27_1761 : Upper (oddPrimorial 27) 1761 585 :=
  upper_step 26 103 1761 585 0
    (by decide) prime_26 upper_26_1761 (lower_trivial (oddPrimorial 26) 17)

theorem upper_28_1761 : Upper (oddPrimorial 28) 1761 585 :=
  upper_step 27 107 1761 585 0
    (by decide) prime_27 upper_27_1761 (lower_trivial (oddPrimorial 27) 16)

theorem upper_29_1761 : Upper (oddPrimorial 29) 1761 585 :=
  upper_step 28 109 1761 585 0
    (by decide) prime_28 upper_28_1761 (lower_trivial (oddPrimorial 28) 16)

theorem upper_30_1761 : Upper (oddPrimorial 30) 1761 585 :=
  upper_step 29 113 1761 585 0
    (by decide) prime_29 upper_29_1761 (lower_trivial (oddPrimorial 29) 15)

theorem upper_4_2513 : Upper (oddPrimorial 4) 2513 1150 :=
  upper_base 2513 46 wheel_upper_98

theorem upper_5_2513 : Upper (oddPrimorial 5) 2513 1047 :=
  upper_step 4 11 2513 1150 103
    (by decide) prime_4 upper_4_2513 lower_4_228

theorem upper_6_2513 : Upper (oddPrimorial 6) 2513 971 :=
  upper_step 5 13 2513 1047 76
    (by decide) prime_5 upper_5_2513 lower_5_193

theorem upper_7_2513 : Upper (oddPrimorial 7) 2513 920 :=
  upper_step 6 17 2513 971 51
    (by decide) prime_6 upper_6_2513 lower_6_147

theorem upper_8_2513 : Upper (oddPrimorial 8) 2513 880 :=
  upper_step 7 19 2513 920 40
    (by decide) prime_7 upper_7_2513 lower_7_132

theorem upper_9_2513 : Upper (oddPrimorial 9) 2513 853 :=
  upper_step 8 23 2513 880 27
    (by decide) prime_8 upper_8_2513 lower_8_109

theorem upper_10_2513 : Upper (oddPrimorial 10) 2513 837 :=
  upper_step 9 29 2513 853 16
    (by decide) prime_9 upper_9_2513 lower_9_86

theorem upper_11_2513 : Upper (oddPrimorial 11) 2513 824 :=
  upper_step 10 31 2513 837 13
    (by decide) prime_10 upper_10_2513 lower_10_81

theorem upper_12_2513 : Upper (oddPrimorial 12) 2513 816 :=
  upper_step 11 37 2513 824 8
    (by decide) prime_11 upper_11_2513 lower_11_67

theorem upper_13_2513 : Upper (oddPrimorial 13) 2513 812 :=
  upper_step 12 41 2513 816 4
    (by decide) prime_12 upper_12_2513 lower_12_61

theorem upper_14_2513 : Upper (oddPrimorial 14) 2513 811 :=
  upper_step 13 43 2513 812 1
    (by decide) prime_13 upper_13_2513 lower_13_58

theorem upper_15_2513 : Upper (oddPrimorial 15) 2513 811 :=
  upper_step 14 47 2513 811 0
    (by decide) prime_14 upper_14_2513 (lower_trivial (oddPrimorial 14) 53)

theorem upper_16_2513 : Upper (oddPrimorial 16) 2513 811 :=
  upper_step 15 53 2513 811 0
    (by decide) prime_15 upper_15_2513 (lower_trivial (oddPrimorial 15) 47)

theorem upper_17_2513 : Upper (oddPrimorial 17) 2513 811 :=
  upper_step 16 59 2513 811 0
    (by decide) prime_16 upper_16_2513 (lower_trivial (oddPrimorial 16) 42)

theorem upper_18_2513 : Upper (oddPrimorial 18) 2513 811 :=
  upper_step 17 61 2513 811 0
    (by decide) prime_17 upper_17_2513 (lower_trivial (oddPrimorial 17) 41)

theorem upper_19_2513 : Upper (oddPrimorial 19) 2513 811 :=
  upper_step 18 67 2513 811 0
    (by decide) prime_18 upper_18_2513 (lower_trivial (oddPrimorial 18) 37)

theorem upper_20_2513 : Upper (oddPrimorial 20) 2513 811 :=
  upper_step 19 71 2513 811 0
    (by decide) prime_19 upper_19_2513 (lower_trivial (oddPrimorial 19) 35)

theorem upper_21_2513 : Upper (oddPrimorial 21) 2513 811 :=
  upper_step 20 73 2513 811 0
    (by decide) prime_20 upper_20_2513 (lower_trivial (oddPrimorial 20) 34)

theorem upper_22_2513 : Upper (oddPrimorial 22) 2513 811 :=
  upper_step 21 79 2513 811 0
    (by decide) prime_21 upper_21_2513 (lower_trivial (oddPrimorial 21) 31)

theorem upper_23_2513 : Upper (oddPrimorial 23) 2513 811 :=
  upper_step 22 83 2513 811 0
    (by decide) prime_22 upper_22_2513 (lower_trivial (oddPrimorial 22) 30)

theorem upper_4_2694 : Upper (oddPrimorial 4) 2694 1233 :=
  upper_base 2694 33 wheel_upper_69

theorem upper_5_2694 : Upper (oddPrimorial 5) 2694 1123 :=
  upper_step 4 11 2694 1233 110
    (by decide) prime_4 upper_4_2694 lower_4_244

theorem upper_6_2694 : Upper (oddPrimorial 6) 2694 1040 :=
  upper_step 5 13 2694 1123 83
    (by decide) prime_5 upper_5_2694 lower_5_207

theorem upper_7_2694 : Upper (oddPrimorial 7) 2694 985 :=
  upper_step 6 17 2694 1040 55
    (by decide) prime_6 upper_6_2694 lower_6_158

theorem upper_8_2694 : Upper (oddPrimorial 8) 2694 942 :=
  upper_step 7 19 2694 985 43
    (by decide) prime_7 upper_7_2694 lower_7_141

theorem upper_9_2694 : Upper (oddPrimorial 9) 2694 913 :=
  upper_step 8 23 2694 942 29
    (by decide) prime_8 upper_8_2694 lower_8_117

theorem upper_10_2694 : Upper (oddPrimorial 10) 2694 894 :=
  upper_step 9 29 2694 913 19
    (by decide) prime_9 upper_9_2694 lower_9_92

theorem upper_11_2694 : Upper (oddPrimorial 11) 2694 880 :=
  upper_step 10 31 2694 894 14
    (by decide) prime_10 upper_10_2694 lower_10_86

theorem upper_12_2694 : Upper (oddPrimorial 12) 2694 872 :=
  upper_step 11 37 2694 880 8
    (by decide) prime_11 upper_11_2694 lower_11_72

theorem upper_13_2694 : Upper (oddPrimorial 13) 2694 866 :=
  upper_step 12 41 2694 872 6
    (by decide) prime_12 upper_12_2694 lower_12_65

theorem upper_14_2694 : Upper (oddPrimorial 14) 2694 863 :=
  upper_step 13 43 2694 866 3
    (by decide) prime_13 upper_13_2694 lower_13_62

theorem upper_15_2694 : Upper (oddPrimorial 15) 2694 863 :=
  upper_step 14 47 2694 863 0
    (by decide) prime_14 upper_14_2694 (lower_trivial (oddPrimorial 14) 57)

theorem upper_16_2694 : Upper (oddPrimorial 16) 2694 863 :=
  upper_step 15 53 2694 863 0
    (by decide) prime_15 upper_15_2694 (lower_trivial (oddPrimorial 15) 50)

theorem upper_17_2694 : Upper (oddPrimorial 17) 2694 863 :=
  upper_step 16 59 2694 863 0
    (by decide) prime_16 upper_16_2694 (lower_trivial (oddPrimorial 16) 45)

theorem upper_18_2694 : Upper (oddPrimorial 18) 2694 863 :=
  upper_step 17 61 2694 863 0
    (by decide) prime_17 upper_17_2694 (lower_trivial (oddPrimorial 17) 44)

theorem upper_19_2694 : Upper (oddPrimorial 19) 2694 863 :=
  upper_step 18 67 2694 863 0
    (by decide) prime_18 upper_18_2694 (lower_trivial (oddPrimorial 18) 40)

theorem upper_20_2694 : Upper (oddPrimorial 20) 2694 863 :=
  upper_step 19 71 2694 863 0
    (by decide) prime_19 upper_19_2694 (lower_trivial (oddPrimorial 19) 37)

theorem upper_21_2694 : Upper (oddPrimorial 21) 2694 863 :=
  upper_step 20 73 2694 863 0
    (by decide) prime_20 upper_20_2694 (lower_trivial (oddPrimorial 20) 36)

theorem upper_22_2694 : Upper (oddPrimorial 22) 2694 863 :=
  upper_step 21 79 2694 863 0
    (by decide) prime_21 upper_21_2694 (lower_trivial (oddPrimorial 21) 34)

theorem upper_4_4219 : Upper (oddPrimorial 4) 4219 1931 :=
  upper_base 4219 11 wheel_upper_19

theorem upper_5_4219 : Upper (oddPrimorial 5) 4219 1758 :=
  upper_step 4 11 4219 1931 173
    (by decide) prime_4 upper_4_4219 lower_4_383

theorem upper_6_4219 : Upper (oddPrimorial 6) 4219 1627 :=
  upper_step 5 13 4219 1758 131
    (by decide) prime_5 upper_5_4219 lower_5_324

theorem upper_7_4219 : Upper (oddPrimorial 7) 4219 1538 :=
  upper_step 6 17 4219 1627 89
    (by decide) prime_6 upper_6_4219 lower_6_248

theorem upper_8_4219 : Upper (oddPrimorial 8) 4219 1467 :=
  upper_step 7 19 4219 1538 71
    (by decide) prime_7 upper_7_4219 lower_7_222

theorem upper_9_4219 : Upper (oddPrimorial 9) 4219 1416 :=
  upper_step 8 23 4219 1467 51
    (by decide) prime_8 upper_8_4219 lower_8_183

theorem upper_10_4219 : Upper (oddPrimorial 10) 4219 1382 :=
  upper_step 9 29 4219 1416 34
    (by decide) prime_9 upper_9_4219 lower_9_145

theorem upper_11_4219 : Upper (oddPrimorial 11) 4219 1354 :=
  upper_step 10 31 4219 1382 28
    (by decide) prime_10 upper_10_4219 lower_10_136

theorem upper_12_4219 : Upper (oddPrimorial 12) 4219 1336 :=
  upper_step 11 37 4219 1354 18
    (by decide) prime_11 upper_11_4219 lower_11_114

theorem upper_13_4219 : Upper (oddPrimorial 13) 4219 1321 :=
  upper_step 12 41 4219 1336 15
    (by decide) prime_12 upper_12_4219 lower_12_102

theorem upper_14_4219 : Upper (oddPrimorial 14) 4219 1311 :=
  upper_step 13 43 4219 1321 10
    (by decide) prime_13 upper_13_4219 lower_13_98

theorem upper_15_4219 : Upper (oddPrimorial 15) 4219 1305 :=
  upper_step 14 47 4219 1311 6
    (by decide) prime_14 upper_14_4219 lower_14_89

theorem upper_4_4758 : Upper (oddPrimorial 4) 4758 2177 :=
  upper_base 4758 17 wheel_upper_33

theorem upper_5_4758 : Upper (oddPrimorial 5) 4758 1981 :=
  upper_step 4 11 4758 2177 196
    (by decide) prime_4 upper_4_4758 lower_4_432

theorem upper_6_4758 : Upper (oddPrimorial 6) 4758 1832 :=
  upper_step 5 13 4758 1981 149
    (by decide) prime_5 upper_5_4758 lower_5_366

theorem upper_7_4758 : Upper (oddPrimorial 7) 4758 1732 :=
  upper_step 6 17 4758 1832 100
    (by decide) prime_6 upper_6_4758 lower_6_279

theorem upper_8_4758 : Upper (oddPrimorial 8) 4758 1650 :=
  upper_step 7 19 4758 1732 82
    (by decide) prime_7 upper_7_4758 lower_7_250

theorem upper_9_4758 : Upper (oddPrimorial 9) 4758 1591 :=
  upper_step 8 23 4758 1650 59
    (by decide) prime_8 upper_8_4758 lower_8_206

theorem upper_10_4758 : Upper (oddPrimorial 10) 4758 1550 :=
  upper_step 9 29 4758 1591 41
    (by decide) prime_9 upper_9_4758 lower_9_164

theorem upper_11_4758 : Upper (oddPrimorial 11) 4758 1517 :=
  upper_step 10 31 4758 1550 33
    (by decide) prime_10 upper_10_4758 lower_10_153

theorem upper_12_4758 : Upper (oddPrimorial 12) 4758 1495 :=
  upper_step 11 37 4758 1517 22
    (by decide) prime_11 upper_11_4758 lower_11_128

theorem upper_13_4758 : Upper (oddPrimorial 13) 4758 1480 :=
  upper_step 12 41 4758 1495 15
    (by decide) prime_12 upper_12_4758 lower_12_116

theorem upper_14_4758 : Upper (oddPrimorial 14) 4758 1466 :=
  upper_step 13 43 4758 1480 14
    (by decide) prime_13 upper_13_4758 lower_13_110

theorem upper_4_11768 : Upper (oddPrimorial 4) 11768 5381 :=
  upper_base 11768 5 wheel_upper_8

theorem upper_5_11768 : Upper (oddPrimorial 5) 11768 4894 :=
  upper_step 4 11 11768 5381 487
    (by decide) prime_4 upper_4_11768 lower_4_1069

theorem upper_6_11768 : Upper (oddPrimorial 6) 11768 4521 :=
  upper_step 5 13 11768 4894 373
    (by decide) prime_5 upper_5_11768 lower_5_905

theorem upper_7_11768 : Upper (oddPrimorial 7) 11768 4262 :=
  upper_step 6 17 11768 4521 259
    (by decide) prime_6 upper_6_11768 lower_6_692

theorem upper_4_13152 : Upper (oddPrimorial 4) 13152 6014 :=
  upper_base 13152 14 wheel_upper_27

theorem upper_5_13152 : Upper (oddPrimorial 5) 13152 5469 :=
  upper_step 4 11 13152 6014 545
    (by decide) prime_4 upper_4_13152 lower_4_1195

theorem upper_6_13152 : Upper (oddPrimorial 6) 13152 5052 :=
  upper_step 5 13 13152 5469 417
    (by decide) prime_5 upper_5_13152 lower_5_1011

end JacobsthalH612
