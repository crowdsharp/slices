import H612.Sieve2_0
import H612.Sieve2_1
import H612.Sieve2_2
import H612.Sieve2_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_1481 : Upper (oddPrimorial 4) 1481 679 :=
  upper_base 1481 7 wheel_upper_11

theorem upper_5_1481 : Upper (oddPrimorial 5) 1481 619 :=
  upper_step 4 11 1481 679 60
    (by decide) prime_4 upper_4_1481 lower_4_134

theorem upper_6_1481 : Upper (oddPrimorial 6) 1481 576 :=
  upper_step 5 13 1481 619 43
    (by decide) prime_5 upper_5_1481 lower_5_113

theorem upper_7_1481 : Upper (oddPrimorial 7) 1481 548 :=
  upper_step 6 17 1481 576 28
    (by decide) prime_6 upper_6_1481 lower_6_87

theorem upper_8_1481 : Upper (oddPrimorial 8) 1481 527 :=
  upper_step 7 19 1481 548 21
    (by decide) prime_7 upper_7_1481 lower_7_77

theorem upper_9_1481 : Upper (oddPrimorial 9) 1481 513 :=
  upper_step 8 23 1481 527 14
    (by decide) prime_8 upper_8_1481 lower_8_64

theorem upper_10_1481 : Upper (oddPrimorial 10) 1481 504 :=
  upper_step 9 29 1481 513 9
    (by decide) prime_9 upper_9_1481 lower_9_51

theorem upper_11_1481 : Upper (oddPrimorial 11) 1481 499 :=
  upper_step 10 31 1481 504 5
    (by decide) prime_10 upper_10_1481 lower_10_47

theorem upper_12_1481 : Upper (oddPrimorial 12) 1481 498 :=
  upper_step 11 37 1481 499 1
    (by decide) prime_11 upper_11_1481 lower_11_40

theorem upper_13_1481 : Upper (oddPrimorial 13) 1481 498 :=
  upper_step 12 41 1481 498 0
    (by decide) prime_12 upper_12_1481 (lower_trivial (oddPrimorial 12) 36)

theorem upper_14_1481 : Upper (oddPrimorial 14) 1481 498 :=
  upper_step 13 43 1481 498 0
    (by decide) prime_13 upper_13_1481 (lower_trivial (oddPrimorial 13) 34)

theorem upper_15_1481 : Upper (oddPrimorial 15) 1481 498 :=
  upper_step 14 47 1481 498 0
    (by decide) prime_14 upper_14_1481 (lower_trivial (oddPrimorial 14) 31)

theorem upper_16_1481 : Upper (oddPrimorial 16) 1481 498 :=
  upper_step 15 53 1481 498 0
    (by decide) prime_15 upper_15_1481 (lower_trivial (oddPrimorial 15) 27)

theorem upper_17_1481 : Upper (oddPrimorial 17) 1481 498 :=
  upper_step 16 59 1481 498 0
    (by decide) prime_16 upper_16_1481 (lower_trivial (oddPrimorial 16) 25)

theorem upper_18_1481 : Upper (oddPrimorial 18) 1481 498 :=
  upper_step 17 61 1481 498 0
    (by decide) prime_17 upper_17_1481 (lower_trivial (oddPrimorial 17) 24)

theorem upper_19_1481 : Upper (oddPrimorial 19) 1481 498 :=
  upper_step 18 67 1481 498 0
    (by decide) prime_18 upper_18_1481 (lower_trivial (oddPrimorial 18) 22)

theorem upper_20_1481 : Upper (oddPrimorial 20) 1481 498 :=
  upper_step 19 71 1481 498 0
    (by decide) prime_19 upper_19_1481 (lower_trivial (oddPrimorial 19) 20)

theorem upper_21_1481 : Upper (oddPrimorial 21) 1481 498 :=
  upper_step 20 73 1481 498 0
    (by decide) prime_20 upper_20_1481 (lower_trivial (oddPrimorial 20) 20)

theorem upper_22_1481 : Upper (oddPrimorial 22) 1481 498 :=
  upper_step 21 79 1481 498 0
    (by decide) prime_21 upper_21_1481 (lower_trivial (oddPrimorial 21) 18)

theorem upper_23_1481 : Upper (oddPrimorial 23) 1481 498 :=
  upper_step 22 83 1481 498 0
    (by decide) prime_22 upper_22_1481 (lower_trivial (oddPrimorial 22) 17)

theorem upper_24_1481 : Upper (oddPrimorial 24) 1481 498 :=
  upper_step 23 89 1481 498 0
    (by decide) prime_23 upper_23_1481 (lower_trivial (oddPrimorial 23) 16)

theorem upper_25_1481 : Upper (oddPrimorial 25) 1481 498 :=
  upper_step 24 97 1481 498 0
    (by decide) prime_24 upper_24_1481 (lower_trivial (oddPrimorial 24) 15)

theorem upper_26_1481 : Upper (oddPrimorial 26) 1481 498 :=
  upper_step 25 101 1481 498 0
    (by decide) prime_25 upper_25_1481 (lower_trivial (oddPrimorial 25) 14)

theorem upper_27_1481 : Upper (oddPrimorial 27) 1481 498 :=
  upper_step 26 103 1481 498 0
    (by decide) prime_26 upper_26_1481 (lower_trivial (oddPrimorial 26) 14)

theorem upper_28_1481 : Upper (oddPrimorial 28) 1481 498 :=
  upper_step 27 107 1481 498 0
    (by decide) prime_27 upper_27_1481 (lower_trivial (oddPrimorial 27) 13)

theorem upper_29_1481 : Upper (oddPrimorial 29) 1481 498 :=
  upper_step 28 109 1481 498 0
    (by decide) prime_28 upper_28_1481 (lower_trivial (oddPrimorial 28) 13)

theorem upper_30_1481 : Upper (oddPrimorial 30) 1481 498 :=
  upper_step 29 113 1481 498 0
    (by decide) prime_29 upper_29_1481 (lower_trivial (oddPrimorial 29) 13)

theorem upper_31_1481 : Upper (oddPrimorial 31) 1481 498 :=
  upper_step 30 127 1481 498 0
    (by decide) prime_30 upper_30_1481 (lower_trivial (oddPrimorial 30) 11)

theorem upper_32_1481 : Upper (oddPrimorial 32) 1481 498 :=
  upper_step 31 131 1481 498 0
    (by decide) prime_31 upper_31_1481 (lower_trivial (oddPrimorial 31) 11)

theorem upper_33_1481 : Upper (oddPrimorial 33) 1481 498 :=
  upper_step 32 137 1481 498 0
    (by decide) prime_32 upper_32_1481 (lower_trivial (oddPrimorial 32) 10)

theorem upper_34_1481 : Upper (oddPrimorial 34) 1481 498 :=
  upper_step 33 139 1481 498 0
    (by decide) prime_33 upper_33_1481 (lower_trivial (oddPrimorial 33) 10)

theorem upper_35_1481 : Upper (oddPrimorial 35) 1481 498 :=
  upper_step 34 149 1481 498 0
    (by decide) prime_34 upper_34_1481 (lower_trivial (oddPrimorial 34) 9)

theorem upper_4_1501 : Upper (oddPrimorial 4) 1501 688 :=
  upper_base 1501 16 wheel_upper_31

theorem upper_5_1501 : Upper (oddPrimorial 5) 1501 628 :=
  upper_step 4 11 1501 688 60
    (by decide) prime_4 upper_4_1501 lower_4_136

theorem upper_6_1501 : Upper (oddPrimorial 6) 1501 585 :=
  upper_step 5 13 1501 628 43
    (by decide) prime_5 upper_5_1501 lower_5_115

theorem upper_7_1501 : Upper (oddPrimorial 7) 1501 557 :=
  upper_step 6 17 1501 585 28
    (by decide) prime_6 upper_6_1501 lower_6_88

theorem upper_8_1501 : Upper (oddPrimorial 8) 1501 537 :=
  upper_step 7 19 1501 557 20
    (by decide) prime_7 upper_7_1501 lower_7_79

theorem upper_9_1501 : Upper (oddPrimorial 9) 1501 523 :=
  upper_step 8 23 1501 537 14
    (by decide) prime_8 upper_8_1501 lower_8_65

theorem upper_10_1501 : Upper (oddPrimorial 10) 1501 514 :=
  upper_step 9 29 1501 523 9
    (by decide) prime_9 upper_9_1501 lower_9_51

theorem upper_11_1501 : Upper (oddPrimorial 11) 1501 508 :=
  upper_step 10 31 1501 514 6
    (by decide) prime_10 upper_10_1501 lower_10_48

theorem upper_12_1501 : Upper (oddPrimorial 12) 1501 507 :=
  upper_step 11 37 1501 508 1
    (by decide) prime_11 upper_11_1501 lower_11_40

theorem upper_13_1501 : Upper (oddPrimorial 13) 1501 507 :=
  upper_step 12 41 1501 507 0
    (by decide) prime_12 upper_12_1501 (lower_trivial (oddPrimorial 12) 36)

theorem upper_14_1501 : Upper (oddPrimorial 14) 1501 507 :=
  upper_step 13 43 1501 507 0
    (by decide) prime_13 upper_13_1501 (lower_trivial (oddPrimorial 13) 34)

theorem upper_15_1501 : Upper (oddPrimorial 15) 1501 507 :=
  upper_step 14 47 1501 507 0
    (by decide) prime_14 upper_14_1501 (lower_trivial (oddPrimorial 14) 31)

theorem upper_16_1501 : Upper (oddPrimorial 16) 1501 507 :=
  upper_step 15 53 1501 507 0
    (by decide) prime_15 upper_15_1501 (lower_trivial (oddPrimorial 15) 28)

theorem upper_17_1501 : Upper (oddPrimorial 17) 1501 507 :=
  upper_step 16 59 1501 507 0
    (by decide) prime_16 upper_16_1501 (lower_trivial (oddPrimorial 16) 25)

theorem upper_18_1501 : Upper (oddPrimorial 18) 1501 507 :=
  upper_step 17 61 1501 507 0
    (by decide) prime_17 upper_17_1501 (lower_trivial (oddPrimorial 17) 24)

theorem upper_19_1501 : Upper (oddPrimorial 19) 1501 507 :=
  upper_step 18 67 1501 507 0
    (by decide) prime_18 upper_18_1501 (lower_trivial (oddPrimorial 18) 22)

theorem upper_20_1501 : Upper (oddPrimorial 20) 1501 507 :=
  upper_step 19 71 1501 507 0
    (by decide) prime_19 upper_19_1501 (lower_trivial (oddPrimorial 19) 21)

theorem upper_21_1501 : Upper (oddPrimorial 21) 1501 507 :=
  upper_step 20 73 1501 507 0
    (by decide) prime_20 upper_20_1501 (lower_trivial (oddPrimorial 20) 20)

theorem upper_22_1501 : Upper (oddPrimorial 22) 1501 507 :=
  upper_step 21 79 1501 507 0
    (by decide) prime_21 upper_21_1501 (lower_trivial (oddPrimorial 21) 19)

theorem upper_23_1501 : Upper (oddPrimorial 23) 1501 507 :=
  upper_step 22 83 1501 507 0
    (by decide) prime_22 upper_22_1501 (lower_trivial (oddPrimorial 22) 18)

theorem upper_24_1501 : Upper (oddPrimorial 24) 1501 507 :=
  upper_step 23 89 1501 507 0
    (by decide) prime_23 upper_23_1501 (lower_trivial (oddPrimorial 23) 16)

theorem upper_25_1501 : Upper (oddPrimorial 25) 1501 507 :=
  upper_step 24 97 1501 507 0
    (by decide) prime_24 upper_24_1501 (lower_trivial (oddPrimorial 24) 15)

theorem upper_26_1501 : Upper (oddPrimorial 26) 1501 507 :=
  upper_step 25 101 1501 507 0
    (by decide) prime_25 upper_25_1501 (lower_trivial (oddPrimorial 25) 14)

theorem upper_27_1501 : Upper (oddPrimorial 27) 1501 507 :=
  upper_step 26 103 1501 507 0
    (by decide) prime_26 upper_26_1501 (lower_trivial (oddPrimorial 26) 14)

theorem upper_28_1501 : Upper (oddPrimorial 28) 1501 507 :=
  upper_step 27 107 1501 507 0
    (by decide) prime_27 upper_27_1501 (lower_trivial (oddPrimorial 27) 14)

theorem upper_29_1501 : Upper (oddPrimorial 29) 1501 507 :=
  upper_step 28 109 1501 507 0
    (by decide) prime_28 upper_28_1501 (lower_trivial (oddPrimorial 28) 13)

theorem upper_30_1501 : Upper (oddPrimorial 30) 1501 507 :=
  upper_step 29 113 1501 507 0
    (by decide) prime_29 upper_29_1501 (lower_trivial (oddPrimorial 29) 13)

theorem upper_31_1501 : Upper (oddPrimorial 31) 1501 507 :=
  upper_step 30 127 1501 507 0
    (by decide) prime_30 upper_30_1501 (lower_trivial (oddPrimorial 30) 11)

theorem upper_32_1501 : Upper (oddPrimorial 32) 1501 507 :=
  upper_step 31 131 1501 507 0
    (by decide) prime_31 upper_31_1501 (lower_trivial (oddPrimorial 31) 11)

theorem upper_33_1501 : Upper (oddPrimorial 33) 1501 507 :=
  upper_step 32 137 1501 507 0
    (by decide) prime_32 upper_32_1501 (lower_trivial (oddPrimorial 32) 10)

theorem upper_34_1501 : Upper (oddPrimorial 34) 1501 507 :=
  upper_step 33 139 1501 507 0
    (by decide) prime_33 upper_33_1501 (lower_trivial (oddPrimorial 33) 10)

theorem upper_4_2090 : Upper (oddPrimorial 4) 2090 958 :=
  upper_base 2090 46 wheel_upper_95

theorem upper_5_2090 : Upper (oddPrimorial 5) 2090 873 :=
  upper_step 4 11 2090 958 85
    (by decide) prime_4 upper_4_2090 lower_4_190

theorem upper_6_2090 : Upper (oddPrimorial 6) 2090 810 :=
  upper_step 5 13 2090 873 63
    (by decide) prime_5 upper_5_2090 lower_5_160

theorem upper_7_2090 : Upper (oddPrimorial 7) 2090 769 :=
  upper_step 6 17 2090 810 41
    (by decide) prime_6 upper_6_2090 lower_6_122

theorem upper_8_2090 : Upper (oddPrimorial 8) 2090 737 :=
  upper_step 7 19 2090 769 32
    (by decide) prime_7 upper_7_2090 lower_7_110

theorem upper_9_2090 : Upper (oddPrimorial 9) 2090 716 :=
  upper_step 8 23 2090 737 21
    (by decide) prime_8 upper_8_2090 lower_8_90

theorem upper_10_2090 : Upper (oddPrimorial 10) 2090 704 :=
  upper_step 9 29 2090 716 12
    (by decide) prime_9 upper_9_2090 lower_9_72

theorem upper_11_2090 : Upper (oddPrimorial 11) 2090 694 :=
  upper_step 10 31 2090 704 10
    (by decide) prime_10 upper_10_2090 lower_10_67

theorem upper_12_2090 : Upper (oddPrimorial 12) 2090 689 :=
  upper_step 11 37 2090 694 5
    (by decide) prime_11 upper_11_2090 lower_11_56

theorem upper_13_2090 : Upper (oddPrimorial 13) 2090 687 :=
  upper_step 12 41 2090 689 2
    (by decide) prime_12 upper_12_2090 lower_12_50

theorem upper_14_2090 : Upper (oddPrimorial 14) 2090 687 :=
  upper_step 13 43 2090 687 0
    (by decide) prime_13 upper_13_2090 (lower_trivial (oddPrimorial 13) 48)

theorem upper_15_2090 : Upper (oddPrimorial 15) 2090 687 :=
  upper_step 14 47 2090 687 0
    (by decide) prime_14 upper_14_2090 (lower_trivial (oddPrimorial 14) 44)

theorem upper_16_2090 : Upper (oddPrimorial 16) 2090 687 :=
  upper_step 15 53 2090 687 0
    (by decide) prime_15 upper_15_2090 (lower_trivial (oddPrimorial 15) 39)

theorem upper_17_2090 : Upper (oddPrimorial 17) 2090 687 :=
  upper_step 16 59 2090 687 0
    (by decide) prime_16 upper_16_2090 (lower_trivial (oddPrimorial 16) 35)

theorem upper_18_2090 : Upper (oddPrimorial 18) 2090 687 :=
  upper_step 17 61 2090 687 0
    (by decide) prime_17 upper_17_2090 (lower_trivial (oddPrimorial 17) 34)

theorem upper_19_2090 : Upper (oddPrimorial 19) 2090 687 :=
  upper_step 18 67 2090 687 0
    (by decide) prime_18 upper_18_2090 (lower_trivial (oddPrimorial 18) 31)

theorem upper_20_2090 : Upper (oddPrimorial 20) 2090 687 :=
  upper_step 19 71 2090 687 0
    (by decide) prime_19 upper_19_2090 (lower_trivial (oddPrimorial 19) 29)

theorem upper_21_2090 : Upper (oddPrimorial 21) 2090 687 :=
  upper_step 20 73 2090 687 0
    (by decide) prime_20 upper_20_2090 (lower_trivial (oddPrimorial 20) 28)

theorem upper_22_2090 : Upper (oddPrimorial 22) 2090 687 :=
  upper_step 21 79 2090 687 0
    (by decide) prime_21 upper_21_2090 (lower_trivial (oddPrimorial 21) 26)

theorem upper_23_2090 : Upper (oddPrimorial 23) 2090 687 :=
  upper_step 22 83 2090 687 0
    (by decide) prime_22 upper_22_2090 (lower_trivial (oddPrimorial 22) 25)

theorem upper_24_2090 : Upper (oddPrimorial 24) 2090 687 :=
  upper_step 23 89 2090 687 0
    (by decide) prime_23 upper_23_2090 (lower_trivial (oddPrimorial 23) 23)

theorem upper_25_2090 : Upper (oddPrimorial 25) 2090 687 :=
  upper_step 24 97 2090 687 0
    (by decide) prime_24 upper_24_2090 (lower_trivial (oddPrimorial 24) 21)

theorem upper_26_2090 : Upper (oddPrimorial 26) 2090 687 :=
  upper_step 25 101 2090 687 0
    (by decide) prime_25 upper_25_2090 (lower_trivial (oddPrimorial 25) 20)

theorem upper_27_2090 : Upper (oddPrimorial 27) 2090 687 :=
  upper_step 26 103 2090 687 0
    (by decide) prime_26 upper_26_2090 (lower_trivial (oddPrimorial 26) 20)

theorem upper_4_2171 : Upper (oddPrimorial 4) 2171 994 :=
  upper_base 2171 34 wheel_upper_71

theorem upper_5_2171 : Upper (oddPrimorial 5) 2171 905 :=
  upper_step 4 11 2171 994 89
    (by decide) prime_4 upper_4_2171 lower_4_197

theorem upper_6_2171 : Upper (oddPrimorial 6) 2171 839 :=
  upper_step 5 13 2171 905 66
    (by decide) prime_5 upper_5_2171 lower_5_167

theorem upper_7_2171 : Upper (oddPrimorial 7) 2171 795 :=
  upper_step 6 17 2171 839 44
    (by decide) prime_6 upper_6_2171 lower_6_127

theorem upper_8_2171 : Upper (oddPrimorial 8) 2171 763 :=
  upper_step 7 19 2171 795 32
    (by decide) prime_7 upper_7_2171 lower_7_114

theorem upper_9_2171 : Upper (oddPrimorial 9) 2171 741 :=
  upper_step 8 23 2171 763 22
    (by decide) prime_8 upper_8_2171 lower_8_94

theorem upper_10_2171 : Upper (oddPrimorial 10) 2171 728 :=
  upper_step 9 29 2171 741 13
    (by decide) prime_9 upper_9_2171 lower_9_74

theorem upper_11_2171 : Upper (oddPrimorial 11) 2171 719 :=
  upper_step 10 31 2171 728 9
    (by decide) prime_10 upper_10_2171 lower_10_70

theorem upper_12_2171 : Upper (oddPrimorial 12) 2171 714 :=
  upper_step 11 37 2171 719 5
    (by decide) prime_11 upper_11_2171 lower_11_58

theorem upper_13_2171 : Upper (oddPrimorial 13) 2171 712 :=
  upper_step 12 41 2171 714 2
    (by decide) prime_12 upper_12_2171 lower_12_52

theorem upper_14_2171 : Upper (oddPrimorial 14) 2171 712 :=
  upper_step 13 43 2171 712 0
    (by decide) prime_13 upper_13_2171 (lower_trivial (oddPrimorial 13) 50)

theorem upper_15_2171 : Upper (oddPrimorial 15) 2171 712 :=
  upper_step 14 47 2171 712 0
    (by decide) prime_14 upper_14_2171 (lower_trivial (oddPrimorial 14) 46)

theorem upper_16_2171 : Upper (oddPrimorial 16) 2171 712 :=
  upper_step 15 53 2171 712 0
    (by decide) prime_15 upper_15_2171 (lower_trivial (oddPrimorial 15) 40)

theorem upper_17_2171 : Upper (oddPrimorial 17) 2171 712 :=
  upper_step 16 59 2171 712 0
    (by decide) prime_16 upper_16_2171 (lower_trivial (oddPrimorial 16) 36)

theorem upper_18_2171 : Upper (oddPrimorial 18) 2171 712 :=
  upper_step 17 61 2171 712 0
    (by decide) prime_17 upper_17_2171 (lower_trivial (oddPrimorial 17) 35)

theorem upper_19_2171 : Upper (oddPrimorial 19) 2171 712 :=
  upper_step 18 67 2171 712 0
    (by decide) prime_18 upper_18_2171 (lower_trivial (oddPrimorial 18) 32)

theorem upper_20_2171 : Upper (oddPrimorial 20) 2171 712 :=
  upper_step 19 71 2171 712 0
    (by decide) prime_19 upper_19_2171 (lower_trivial (oddPrimorial 19) 30)

theorem upper_21_2171 : Upper (oddPrimorial 21) 2171 712 :=
  upper_step 20 73 2171 712 0
    (by decide) prime_20 upper_20_2171 (lower_trivial (oddPrimorial 20) 29)

theorem upper_22_2171 : Upper (oddPrimorial 22) 2171 712 :=
  upper_step 21 79 2171 712 0
    (by decide) prime_21 upper_21_2171 (lower_trivial (oddPrimorial 21) 27)

theorem upper_23_2171 : Upper (oddPrimorial 23) 2171 712 :=
  upper_step 22 83 2171 712 0
    (by decide) prime_22 upper_22_2171 (lower_trivial (oddPrimorial 22) 26)

theorem upper_24_2171 : Upper (oddPrimorial 24) 2171 712 :=
  upper_step 23 89 2171 712 0
    (by decide) prime_23 upper_23_2171 (lower_trivial (oddPrimorial 23) 24)

theorem upper_25_2171 : Upper (oddPrimorial 25) 2171 712 :=
  upper_step 24 97 2171 712 0
    (by decide) prime_24 upper_24_2171 (lower_trivial (oddPrimorial 24) 22)

theorem upper_26_2171 : Upper (oddPrimorial 26) 2171 712 :=
  upper_step 25 101 2171 712 0
    (by decide) prime_25 upper_25_2171 (lower_trivial (oddPrimorial 25) 21)

theorem upper_4_3150 : Upper (oddPrimorial 4) 3150 1440 :=
  upper_base 3150 0 wheel_upper_0

theorem upper_5_3150 : Upper (oddPrimorial 5) 3150 1311 :=
  upper_step 4 11 3150 1440 129
    (by decide) prime_4 upper_4_3150 lower_4_286

theorem upper_6_3150 : Upper (oddPrimorial 6) 3150 1214 :=
  upper_step 5 13 3150 1311 97
    (by decide) prime_5 upper_5_3150 lower_5_242

theorem upper_7_3150 : Upper (oddPrimorial 7) 3150 1149 :=
  upper_step 6 17 3150 1214 65
    (by decide) prime_6 upper_6_3150 lower_6_185

theorem upper_8_3150 : Upper (oddPrimorial 8) 3150 1096 :=
  upper_step 7 19 3150 1149 53
    (by decide) prime_7 upper_7_3150 lower_7_165

theorem upper_9_3150 : Upper (oddPrimorial 9) 3150 1060 :=
  upper_step 8 23 3150 1096 36
    (by decide) prime_8 upper_8_3150 lower_8_136

theorem upper_10_3150 : Upper (oddPrimorial 10) 3150 1037 :=
  upper_step 9 29 3150 1060 23
    (by decide) prime_9 upper_9_3150 lower_9_108

theorem upper_11_3150 : Upper (oddPrimorial 11) 3150 1018 :=
  upper_step 10 31 3150 1037 19
    (by decide) prime_10 upper_10_3150 lower_10_101

theorem upper_12_3150 : Upper (oddPrimorial 12) 3150 1006 :=
  upper_step 11 37 3150 1018 12
    (by decide) prime_11 upper_11_3150 lower_11_85

theorem upper_13_3150 : Upper (oddPrimorial 13) 3150 998 :=
  upper_step 12 41 3150 1006 8
    (by decide) prime_12 upper_12_3150 lower_12_76

theorem upper_14_3150 : Upper (oddPrimorial 14) 3150 994 :=
  upper_step 13 43 3150 998 4
    (by decide) prime_13 upper_13_3150 lower_13_73

theorem upper_15_3150 : Upper (oddPrimorial 15) 3150 992 :=
  upper_step 14 47 3150 994 2
    (by decide) prime_14 upper_14_3150 lower_14_67

theorem upper_16_3150 : Upper (oddPrimorial 16) 3150 992 :=
  upper_step 15 53 3150 992 0
    (by decide) prime_15 upper_15_3150 (lower_trivial (oddPrimorial 15) 59)

theorem upper_17_3150 : Upper (oddPrimorial 17) 3150 992 :=
  upper_step 16 59 3150 992 0
    (by decide) prime_16 upper_16_3150 (lower_trivial (oddPrimorial 16) 53)

theorem upper_18_3150 : Upper (oddPrimorial 18) 3150 992 :=
  upper_step 17 61 3150 992 0
    (by decide) prime_17 upper_17_3150 (lower_trivial (oddPrimorial 17) 51)

theorem upper_19_3150 : Upper (oddPrimorial 19) 3150 992 :=
  upper_step 18 67 3150 992 0
    (by decide) prime_18 upper_18_3150 (lower_trivial (oddPrimorial 18) 47)

theorem upper_4_3338 : Upper (oddPrimorial 4) 3338 1527 :=
  upper_base 3338 39 wheel_upper_83

theorem upper_5_3338 : Upper (oddPrimorial 5) 3338 1390 :=
  upper_step 4 11 3338 1527 137
    (by decide) prime_4 upper_4_3338 lower_4_303

theorem upper_6_3338 : Upper (oddPrimorial 6) 3338 1287 :=
  upper_step 5 13 3338 1390 103
    (by decide) prime_5 upper_5_3338 lower_5_256

theorem upper_7_3338 : Upper (oddPrimorial 7) 3338 1218 :=
  upper_step 6 17 3338 1287 69
    (by decide) prime_6 upper_6_3338 lower_6_196

theorem upper_8_3338 : Upper (oddPrimorial 8) 3338 1164 :=
  upper_step 7 19 3338 1218 54
    (by decide) prime_7 upper_7_3338 lower_7_175

theorem upper_9_3338 : Upper (oddPrimorial 9) 3338 1125 :=
  upper_step 8 23 3338 1164 39
    (by decide) prime_8 upper_8_3338 lower_8_145

theorem upper_10_3338 : Upper (oddPrimorial 10) 3338 1102 :=
  upper_step 9 29 3338 1125 23
    (by decide) prime_9 upper_9_3338 lower_9_115

theorem upper_11_3338 : Upper (oddPrimorial 11) 3338 1082 :=
  upper_step 10 31 3338 1102 20
    (by decide) prime_10 upper_10_3338 lower_10_107

theorem upper_12_3338 : Upper (oddPrimorial 12) 3338 1069 :=
  upper_step 11 37 3338 1082 13
    (by decide) prime_11 upper_11_3338 lower_11_90

theorem upper_13_3338 : Upper (oddPrimorial 13) 3338 1060 :=
  upper_step 12 41 3338 1069 9
    (by decide) prime_12 upper_12_3338 lower_12_81

theorem upper_14_3338 : Upper (oddPrimorial 14) 3338 1054 :=
  upper_step 13 43 3338 1060 6
    (by decide) prime_13 upper_13_3338 lower_13_77

theorem upper_15_3338 : Upper (oddPrimorial 15) 3338 1052 :=
  upper_step 14 47 3338 1054 2
    (by decide) prime_14 upper_14_3338 lower_14_71

theorem upper_16_3338 : Upper (oddPrimorial 16) 3338 1052 :=
  upper_step 15 53 3338 1052 0
    (by decide) prime_15 upper_15_3338 (lower_trivial (oddPrimorial 15) 62)

theorem upper_17_3338 : Upper (oddPrimorial 17) 3338 1052 :=
  upper_step 16 59 3338 1052 0
    (by decide) prime_16 upper_16_3338 (lower_trivial (oddPrimorial 16) 56)

theorem upper_18_3338 : Upper (oddPrimorial 18) 3338 1052 :=
  upper_step 17 61 3338 1052 0
    (by decide) prime_17 upper_17_3338 (lower_trivial (oddPrimorial 17) 54)

theorem upper_4_6043 : Upper (oddPrimorial 4) 6043 2764 :=
  upper_base 6043 28 wheel_upper_58

theorem upper_5_6043 : Upper (oddPrimorial 5) 6043 2515 :=
  upper_step 4 11 6043 2764 249
    (by decide) prime_4 upper_4_6043 lower_4_549

theorem upper_6_6043 : Upper (oddPrimorial 6) 6043 2326 :=
  upper_step 5 13 6043 2515 189
    (by decide) prime_5 upper_5_6043 lower_5_464

theorem upper_7_6043 : Upper (oddPrimorial 7) 6043 2196 :=
  upper_step 6 17 6043 2326 130
    (by decide) prime_6 upper_6_6043 lower_6_355

theorem upper_8_6043 : Upper (oddPrimorial 8) 6043 2091 :=
  upper_step 7 19 6043 2196 105
    (by decide) prime_7 upper_7_6043 lower_7_318

theorem upper_9_6043 : Upper (oddPrimorial 9) 6043 2013 :=
  upper_step 8 23 6043 2091 78
    (by decide) prime_8 upper_8_6043 lower_8_262

theorem upper_10_6043 : Upper (oddPrimorial 10) 6043 1959 :=
  upper_step 9 29 6043 2013 54
    (by decide) prime_9 upper_9_6043 lower_9_208

theorem upper_11_6043 : Upper (oddPrimorial 11) 6043 1915 :=
  upper_step 10 31 6043 1959 44
    (by decide) prime_10 upper_10_6043 lower_10_194

theorem upper_4_7213 : Upper (oddPrimorial 4) 7213 3299 :=
  upper_base 7213 35 wheel_upper_73

theorem upper_5_7213 : Upper (oddPrimorial 5) 7213 3001 :=
  upper_step 4 11 7213 3299 298
    (by decide) prime_4 upper_4_7213 lower_4_655

theorem upper_6_7213 : Upper (oddPrimorial 6) 7213 2774 :=
  upper_step 5 13 7213 3001 227
    (by decide) prime_5 upper_5_7213 lower_5_554

theorem upper_7_7213 : Upper (oddPrimorial 7) 7213 2618 :=
  upper_step 6 17 7213 2774 156
    (by decide) prime_6 upper_6_7213 lower_6_424

theorem upper_8_7213 : Upper (oddPrimorial 8) 7213 2491 :=
  upper_step 7 19 7213 2618 127
    (by decide) prime_7 upper_7_7213 lower_7_379

theorem upper_9_7213 : Upper (oddPrimorial 9) 7213 2398 :=
  upper_step 8 23 7213 2491 93
    (by decide) prime_8 upper_8_7213 lower_8_313

theorem upper_10_7213 : Upper (oddPrimorial 10) 7213 2332 :=
  upper_step 9 29 7213 2398 66
    (by decide) prime_9 upper_9_7213 lower_9_248

end JacobsthalH612
