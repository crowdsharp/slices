import H612.Sieve2_0
import H612.Sieve2_1
import H612.Sieve2_2
import H612.Sieve2_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_1425 : Upper (oddPrimorial 4) 1425 653 :=
  upper_base 1425 29 wheel_upper_60

theorem upper_5_1425 : Upper (oddPrimorial 5) 1425 596 :=
  upper_step 4 11 1425 653 57
    (by decide) prime_4 upper_4_1425 lower_4_129

theorem upper_6_1425 : Upper (oddPrimorial 6) 1425 554 :=
  upper_step 5 13 1425 596 42
    (by decide) prime_5 upper_5_1425 lower_5_109

theorem upper_7_1425 : Upper (oddPrimorial 7) 1425 528 :=
  upper_step 6 17 1425 554 26
    (by decide) prime_6 upper_6_1425 lower_6_83

theorem upper_8_1425 : Upper (oddPrimorial 8) 1425 508 :=
  upper_step 7 19 1425 528 20
    (by decide) prime_7 upper_7_1425 lower_7_75

theorem upper_9_1425 : Upper (oddPrimorial 9) 1425 496 :=
  upper_step 8 23 1425 508 12
    (by decide) prime_8 upper_8_1425 lower_8_61

theorem upper_10_1425 : Upper (oddPrimorial 10) 1425 488 :=
  upper_step 9 29 1425 496 8
    (by decide) prime_9 upper_9_1425 lower_9_49

theorem upper_11_1425 : Upper (oddPrimorial 11) 1425 484 :=
  upper_step 10 31 1425 488 4
    (by decide) prime_10 upper_10_1425 lower_10_45

theorem upper_12_1425 : Upper (oddPrimorial 12) 1425 483 :=
  upper_step 11 37 1425 484 1
    (by decide) prime_11 upper_11_1425 lower_11_38

theorem upper_13_1425 : Upper (oddPrimorial 13) 1425 483 :=
  upper_step 12 41 1425 483 0
    (by decide) prime_12 upper_12_1425 (lower_trivial (oddPrimorial 12) 34)

theorem upper_14_1425 : Upper (oddPrimorial 14) 1425 483 :=
  upper_step 13 43 1425 483 0
    (by decide) prime_13 upper_13_1425 (lower_trivial (oddPrimorial 13) 33)

theorem upper_15_1425 : Upper (oddPrimorial 15) 1425 483 :=
  upper_step 14 47 1425 483 0
    (by decide) prime_14 upper_14_1425 (lower_trivial (oddPrimorial 14) 30)

theorem upper_16_1425 : Upper (oddPrimorial 16) 1425 483 :=
  upper_step 15 53 1425 483 0
    (by decide) prime_15 upper_15_1425 (lower_trivial (oddPrimorial 15) 26)

theorem upper_17_1425 : Upper (oddPrimorial 17) 1425 483 :=
  upper_step 16 59 1425 483 0
    (by decide) prime_16 upper_16_1425 (lower_trivial (oddPrimorial 16) 24)

theorem upper_18_1425 : Upper (oddPrimorial 18) 1425 483 :=
  upper_step 17 61 1425 483 0
    (by decide) prime_17 upper_17_1425 (lower_trivial (oddPrimorial 17) 23)

theorem upper_19_1425 : Upper (oddPrimorial 19) 1425 483 :=
  upper_step 18 67 1425 483 0
    (by decide) prime_18 upper_18_1425 (lower_trivial (oddPrimorial 18) 21)

theorem upper_20_1425 : Upper (oddPrimorial 20) 1425 483 :=
  upper_step 19 71 1425 483 0
    (by decide) prime_19 upper_19_1425 (lower_trivial (oddPrimorial 19) 20)

theorem upper_21_1425 : Upper (oddPrimorial 21) 1425 483 :=
  upper_step 20 73 1425 483 0
    (by decide) prime_20 upper_20_1425 (lower_trivial (oddPrimorial 20) 19)

theorem upper_22_1425 : Upper (oddPrimorial 22) 1425 483 :=
  upper_step 21 79 1425 483 0
    (by decide) prime_21 upper_21_1425 (lower_trivial (oddPrimorial 21) 18)

theorem upper_23_1425 : Upper (oddPrimorial 23) 1425 483 :=
  upper_step 22 83 1425 483 0
    (by decide) prime_22 upper_22_1425 (lower_trivial (oddPrimorial 22) 17)

theorem upper_24_1425 : Upper (oddPrimorial 24) 1425 483 :=
  upper_step 23 89 1425 483 0
    (by decide) prime_23 upper_23_1425 (lower_trivial (oddPrimorial 23) 16)

theorem upper_25_1425 : Upper (oddPrimorial 25) 1425 483 :=
  upper_step 24 97 1425 483 0
    (by decide) prime_24 upper_24_1425 (lower_trivial (oddPrimorial 24) 14)

theorem upper_26_1425 : Upper (oddPrimorial 26) 1425 483 :=
  upper_step 25 101 1425 483 0
    (by decide) prime_25 upper_25_1425 (lower_trivial (oddPrimorial 25) 14)

theorem upper_27_1425 : Upper (oddPrimorial 27) 1425 483 :=
  upper_step 26 103 1425 483 0
    (by decide) prime_26 upper_26_1425 (lower_trivial (oddPrimorial 26) 13)

theorem upper_28_1425 : Upper (oddPrimorial 28) 1425 483 :=
  upper_step 27 107 1425 483 0
    (by decide) prime_27 upper_27_1425 (lower_trivial (oddPrimorial 27) 13)

theorem upper_29_1425 : Upper (oddPrimorial 29) 1425 483 :=
  upper_step 28 109 1425 483 0
    (by decide) prime_28 upper_28_1425 (lower_trivial (oddPrimorial 28) 13)

theorem upper_30_1425 : Upper (oddPrimorial 30) 1425 483 :=
  upper_step 29 113 1425 483 0
    (by decide) prime_29 upper_29_1425 (lower_trivial (oddPrimorial 29) 12)

theorem upper_31_1425 : Upper (oddPrimorial 31) 1425 483 :=
  upper_step 30 127 1425 483 0
    (by decide) prime_30 upper_30_1425 (lower_trivial (oddPrimorial 30) 11)

theorem upper_32_1425 : Upper (oddPrimorial 32) 1425 483 :=
  upper_step 31 131 1425 483 0
    (by decide) prime_31 upper_31_1425 (lower_trivial (oddPrimorial 31) 10)

theorem upper_33_1425 : Upper (oddPrimorial 33) 1425 483 :=
  upper_step 32 137 1425 483 0
    (by decide) prime_32 upper_32_1425 (lower_trivial (oddPrimorial 32) 10)

theorem upper_34_1425 : Upper (oddPrimorial 34) 1425 483 :=
  upper_step 33 139 1425 483 0
    (by decide) prime_33 upper_33_1425 (lower_trivial (oddPrimorial 33) 10)

theorem upper_35_1425 : Upper (oddPrimorial 35) 1425 483 :=
  upper_step 34 149 1425 483 0
    (by decide) prime_34 upper_34_1425 (lower_trivial (oddPrimorial 34) 9)

theorem upper_36_1425 : Upper (oddPrimorial 36) 1425 483 :=
  upper_step 35 151 1425 483 0
    (by decide) prime_35 upper_35_1425 (lower_trivial (oddPrimorial 35) 9)

theorem upper_4_1609 : Upper (oddPrimorial 4) 1609 737 :=
  upper_base 1609 17 wheel_upper_34

theorem upper_5_1609 : Upper (oddPrimorial 5) 1609 672 :=
  upper_step 4 11 1609 737 65
    (by decide) prime_4 upper_4_1609 lower_4_146

theorem upper_6_1609 : Upper (oddPrimorial 6) 1609 624 :=
  upper_step 5 13 1609 672 48
    (by decide) prime_5 upper_5_1609 lower_5_123

theorem upper_7_1609 : Upper (oddPrimorial 7) 1609 594 :=
  upper_step 6 17 1609 624 30
    (by decide) prime_6 upper_6_1609 lower_6_94

theorem upper_8_1609 : Upper (oddPrimorial 8) 1609 571 :=
  upper_step 7 19 1609 594 23
    (by decide) prime_7 upper_7_1609 lower_7_84

theorem upper_9_1609 : Upper (oddPrimorial 9) 1609 557 :=
  upper_step 8 23 1609 571 14
    (by decide) prime_8 upper_8_1609 lower_8_69

theorem upper_10_1609 : Upper (oddPrimorial 10) 1609 549 :=
  upper_step 9 29 1609 557 8
    (by decide) prime_9 upper_9_1609 lower_9_55

theorem upper_11_1609 : Upper (oddPrimorial 11) 1609 542 :=
  upper_step 10 31 1609 549 7
    (by decide) prime_10 upper_10_1609 lower_10_51

theorem upper_12_1609 : Upper (oddPrimorial 12) 1609 540 :=
  upper_step 11 37 1609 542 2
    (by decide) prime_11 upper_11_1609 lower_11_43

theorem upper_13_1609 : Upper (oddPrimorial 13) 1609 540 :=
  upper_step 12 41 1609 540 0
    (by decide) prime_12 upper_12_1609 (lower_trivial (oddPrimorial 12) 39)

theorem upper_14_1609 : Upper (oddPrimorial 14) 1609 540 :=
  upper_step 13 43 1609 540 0
    (by decide) prime_13 upper_13_1609 (lower_trivial (oddPrimorial 13) 37)

theorem upper_15_1609 : Upper (oddPrimorial 15) 1609 540 :=
  upper_step 14 47 1609 540 0
    (by decide) prime_14 upper_14_1609 (lower_trivial (oddPrimorial 14) 34)

theorem upper_16_1609 : Upper (oddPrimorial 16) 1609 540 :=
  upper_step 15 53 1609 540 0
    (by decide) prime_15 upper_15_1609 (lower_trivial (oddPrimorial 15) 30)

theorem upper_17_1609 : Upper (oddPrimorial 17) 1609 540 :=
  upper_step 16 59 1609 540 0
    (by decide) prime_16 upper_16_1609 (lower_trivial (oddPrimorial 16) 27)

theorem upper_18_1609 : Upper (oddPrimorial 18) 1609 540 :=
  upper_step 17 61 1609 540 0
    (by decide) prime_17 upper_17_1609 (lower_trivial (oddPrimorial 17) 26)

theorem upper_19_1609 : Upper (oddPrimorial 19) 1609 540 :=
  upper_step 18 67 1609 540 0
    (by decide) prime_18 upper_18_1609 (lower_trivial (oddPrimorial 18) 24)

theorem upper_20_1609 : Upper (oddPrimorial 20) 1609 540 :=
  upper_step 19 71 1609 540 0
    (by decide) prime_19 upper_19_1609 (lower_trivial (oddPrimorial 19) 22)

theorem upper_21_1609 : Upper (oddPrimorial 21) 1609 540 :=
  upper_step 20 73 1609 540 0
    (by decide) prime_20 upper_20_1609 (lower_trivial (oddPrimorial 20) 22)

theorem upper_22_1609 : Upper (oddPrimorial 22) 1609 540 :=
  upper_step 21 79 1609 540 0
    (by decide) prime_21 upper_21_1609 (lower_trivial (oddPrimorial 21) 20)

theorem upper_23_1609 : Upper (oddPrimorial 23) 1609 540 :=
  upper_step 22 83 1609 540 0
    (by decide) prime_22 upper_22_1609 (lower_trivial (oddPrimorial 22) 19)

theorem upper_24_1609 : Upper (oddPrimorial 24) 1609 540 :=
  upper_step 23 89 1609 540 0
    (by decide) prime_23 upper_23_1609 (lower_trivial (oddPrimorial 23) 18)

theorem upper_25_1609 : Upper (oddPrimorial 25) 1609 540 :=
  upper_step 24 97 1609 540 0
    (by decide) prime_24 upper_24_1609 (lower_trivial (oddPrimorial 24) 16)

theorem upper_26_1609 : Upper (oddPrimorial 26) 1609 540 :=
  upper_step 25 101 1609 540 0
    (by decide) prime_25 upper_25_1609 (lower_trivial (oddPrimorial 25) 15)

theorem upper_27_1609 : Upper (oddPrimorial 27) 1609 540 :=
  upper_step 26 103 1609 540 0
    (by decide) prime_26 upper_26_1609 (lower_trivial (oddPrimorial 26) 15)

theorem upper_28_1609 : Upper (oddPrimorial 28) 1609 540 :=
  upper_step 27 107 1609 540 0
    (by decide) prime_27 upper_27_1609 (lower_trivial (oddPrimorial 27) 15)

theorem upper_29_1609 : Upper (oddPrimorial 29) 1609 540 :=
  upper_step 28 109 1609 540 0
    (by decide) prime_28 upper_28_1609 (lower_trivial (oddPrimorial 28) 14)

theorem upper_30_1609 : Upper (oddPrimorial 30) 1609 540 :=
  upper_step 29 113 1609 540 0
    (by decide) prime_29 upper_29_1609 (lower_trivial (oddPrimorial 29) 14)

theorem upper_31_1609 : Upper (oddPrimorial 31) 1609 540 :=
  upper_step 30 127 1609 540 0
    (by decide) prime_30 upper_30_1609 (lower_trivial (oddPrimorial 30) 12)

theorem upper_32_1609 : Upper (oddPrimorial 32) 1609 540 :=
  upper_step 31 131 1609 540 0
    (by decide) prime_31 upper_31_1609 (lower_trivial (oddPrimorial 31) 12)

theorem upper_33_1609 : Upper (oddPrimorial 33) 1609 540 :=
  upper_step 32 137 1609 540 0
    (by decide) prime_32 upper_32_1609 (lower_trivial (oddPrimorial 32) 11)

theorem upper_4_2052 : Upper (oddPrimorial 4) 2052 939 :=
  upper_base 2052 27 wheel_upper_57

theorem upper_5_2052 : Upper (oddPrimorial 5) 2052 855 :=
  upper_step 4 11 2052 939 84
    (by decide) prime_4 upper_4_2052 lower_4_186

theorem upper_6_2052 : Upper (oddPrimorial 6) 2052 793 :=
  upper_step 5 13 2052 855 62
    (by decide) prime_5 upper_5_2052 lower_5_157

theorem upper_7_2052 : Upper (oddPrimorial 7) 2052 752 :=
  upper_step 6 17 2052 793 41
    (by decide) prime_6 upper_6_2052 lower_6_120

theorem upper_8_2052 : Upper (oddPrimorial 8) 2052 721 :=
  upper_step 7 19 2052 752 31
    (by decide) prime_7 upper_7_2052 lower_7_108

theorem upper_9_2052 : Upper (oddPrimorial 9) 2052 701 :=
  upper_step 8 23 2052 721 20
    (by decide) prime_8 upper_8_2052 lower_8_89

theorem upper_10_2052 : Upper (oddPrimorial 10) 2052 690 :=
  upper_step 9 29 2052 701 11
    (by decide) prime_9 upper_9_2052 lower_9_70

theorem upper_11_2052 : Upper (oddPrimorial 11) 2052 679 :=
  upper_step 10 31 2052 690 11
    (by decide) prime_10 upper_10_2052 lower_10_66

theorem upper_12_2052 : Upper (oddPrimorial 12) 2052 675 :=
  upper_step 11 37 2052 679 4
    (by decide) prime_11 upper_11_2052 lower_11_55

theorem upper_13_2052 : Upper (oddPrimorial 13) 2052 673 :=
  upper_step 12 41 2052 675 2
    (by decide) prime_12 upper_12_2052 lower_12_50

theorem upper_14_2052 : Upper (oddPrimorial 14) 2052 673 :=
  upper_step 13 43 2052 673 0
    (by decide) prime_13 upper_13_2052 (lower_trivial (oddPrimorial 13) 47)

theorem upper_15_2052 : Upper (oddPrimorial 15) 2052 673 :=
  upper_step 14 47 2052 673 0
    (by decide) prime_14 upper_14_2052 (lower_trivial (oddPrimorial 14) 43)

theorem upper_16_2052 : Upper (oddPrimorial 16) 2052 673 :=
  upper_step 15 53 2052 673 0
    (by decide) prime_15 upper_15_2052 (lower_trivial (oddPrimorial 15) 38)

theorem upper_17_2052 : Upper (oddPrimorial 17) 2052 673 :=
  upper_step 16 59 2052 673 0
    (by decide) prime_16 upper_16_2052 (lower_trivial (oddPrimorial 16) 34)

theorem upper_18_2052 : Upper (oddPrimorial 18) 2052 673 :=
  upper_step 17 61 2052 673 0
    (by decide) prime_17 upper_17_2052 (lower_trivial (oddPrimorial 17) 33)

theorem upper_19_2052 : Upper (oddPrimorial 19) 2052 673 :=
  upper_step 18 67 2052 673 0
    (by decide) prime_18 upper_18_2052 (lower_trivial (oddPrimorial 18) 30)

theorem upper_20_2052 : Upper (oddPrimorial 20) 2052 673 :=
  upper_step 19 71 2052 673 0
    (by decide) prime_19 upper_19_2052 (lower_trivial (oddPrimorial 19) 28)

theorem upper_21_2052 : Upper (oddPrimorial 21) 2052 673 :=
  upper_step 20 73 2052 673 0
    (by decide) prime_20 upper_20_2052 (lower_trivial (oddPrimorial 20) 28)

theorem upper_22_2052 : Upper (oddPrimorial 22) 2052 673 :=
  upper_step 21 79 2052 673 0
    (by decide) prime_21 upper_21_2052 (lower_trivial (oddPrimorial 21) 25)

theorem upper_23_2052 : Upper (oddPrimorial 23) 2052 673 :=
  upper_step 22 83 2052 673 0
    (by decide) prime_22 upper_22_2052 (lower_trivial (oddPrimorial 22) 24)

theorem upper_24_2052 : Upper (oddPrimorial 24) 2052 673 :=
  upper_step 23 89 2052 673 0
    (by decide) prime_23 upper_23_2052 (lower_trivial (oddPrimorial 23) 23)

theorem upper_25_2052 : Upper (oddPrimorial 25) 2052 673 :=
  upper_step 24 97 2052 673 0
    (by decide) prime_24 upper_24_2052 (lower_trivial (oddPrimorial 24) 21)

theorem upper_26_2052 : Upper (oddPrimorial 26) 2052 673 :=
  upper_step 25 101 2052 673 0
    (by decide) prime_25 upper_25_2052 (lower_trivial (oddPrimorial 25) 20)

theorem upper_27_2052 : Upper (oddPrimorial 27) 2052 673 :=
  upper_step 26 103 2052 673 0
    (by decide) prime_26 upper_26_2052 (lower_trivial (oddPrimorial 26) 19)

theorem upper_28_2052 : Upper (oddPrimorial 28) 2052 673 :=
  upper_step 27 107 2052 673 0
    (by decide) prime_27 upper_27_2052 (lower_trivial (oddPrimorial 27) 19)

theorem upper_4_2214 : Upper (oddPrimorial 4) 2214 1014 :=
  upper_base 2214 6 wheel_upper_9

theorem upper_5_2214 : Upper (oddPrimorial 5) 2214 924 :=
  upper_step 4 11 2214 1014 90
    (by decide) prime_4 upper_4_2214 lower_4_201

theorem upper_6_2214 : Upper (oddPrimorial 6) 2214 857 :=
  upper_step 5 13 2214 924 67
    (by decide) prime_5 upper_5_2214 lower_5_170

theorem upper_7_2214 : Upper (oddPrimorial 7) 2214 812 :=
  upper_step 6 17 2214 857 45
    (by decide) prime_6 upper_6_2214 lower_6_130

theorem upper_8_2214 : Upper (oddPrimorial 8) 2214 779 :=
  upper_step 7 19 2214 812 33
    (by decide) prime_7 upper_7_2214 lower_7_116

theorem upper_9_2214 : Upper (oddPrimorial 9) 2214 756 :=
  upper_step 8 23 2214 779 23
    (by decide) prime_8 upper_8_2214 lower_8_96

theorem upper_10_2214 : Upper (oddPrimorial 10) 2214 742 :=
  upper_step 9 29 2214 756 14
    (by decide) prime_9 upper_9_2214 lower_9_76

theorem upper_11_2214 : Upper (oddPrimorial 11) 2214 732 :=
  upper_step 10 31 2214 742 10
    (by decide) prime_10 upper_10_2214 lower_10_71

theorem upper_12_2214 : Upper (oddPrimorial 12) 2214 727 :=
  upper_step 11 37 2214 732 5
    (by decide) prime_11 upper_11_2214 lower_11_59

theorem upper_13_2214 : Upper (oddPrimorial 13) 2214 725 :=
  upper_step 12 41 2214 727 2
    (by decide) prime_12 upper_12_2214 lower_12_54

theorem upper_14_2214 : Upper (oddPrimorial 14) 2214 724 :=
  upper_step 13 43 2214 725 1
    (by decide) prime_13 upper_13_2214 lower_13_51

theorem upper_15_2214 : Upper (oddPrimorial 15) 2214 724 :=
  upper_step 14 47 2214 724 0
    (by decide) prime_14 upper_14_2214 (lower_trivial (oddPrimorial 14) 47)

theorem upper_16_2214 : Upper (oddPrimorial 16) 2214 724 :=
  upper_step 15 53 2214 724 0
    (by decide) prime_15 upper_15_2214 (lower_trivial (oddPrimorial 15) 41)

theorem upper_17_2214 : Upper (oddPrimorial 17) 2214 724 :=
  upper_step 16 59 2214 724 0
    (by decide) prime_16 upper_16_2214 (lower_trivial (oddPrimorial 16) 37)

theorem upper_18_2214 : Upper (oddPrimorial 18) 2214 724 :=
  upper_step 17 61 2214 724 0
    (by decide) prime_17 upper_17_2214 (lower_trivial (oddPrimorial 17) 36)

theorem upper_19_2214 : Upper (oddPrimorial 19) 2214 724 :=
  upper_step 18 67 2214 724 0
    (by decide) prime_18 upper_18_2214 (lower_trivial (oddPrimorial 18) 33)

theorem upper_20_2214 : Upper (oddPrimorial 20) 2214 724 :=
  upper_step 19 71 2214 724 0
    (by decide) prime_19 upper_19_2214 (lower_trivial (oddPrimorial 19) 31)

theorem upper_21_2214 : Upper (oddPrimorial 21) 2214 724 :=
  upper_step 20 73 2214 724 0
    (by decide) prime_20 upper_20_2214 (lower_trivial (oddPrimorial 20) 30)

theorem upper_22_2214 : Upper (oddPrimorial 22) 2214 724 :=
  upper_step 21 79 2214 724 0
    (by decide) prime_21 upper_21_2214 (lower_trivial (oddPrimorial 21) 28)

theorem upper_23_2214 : Upper (oddPrimorial 23) 2214 724 :=
  upper_step 22 83 2214 724 0
    (by decide) prime_22 upper_22_2214 (lower_trivial (oddPrimorial 22) 26)

theorem upper_24_2214 : Upper (oddPrimorial 24) 2214 724 :=
  upper_step 23 89 2214 724 0
    (by decide) prime_23 upper_23_2214 (lower_trivial (oddPrimorial 23) 24)

theorem upper_25_2214 : Upper (oddPrimorial 25) 2214 724 :=
  upper_step 24 97 2214 724 0
    (by decide) prime_24 upper_24_2214 (lower_trivial (oddPrimorial 24) 22)

theorem upper_4_3063 : Upper (oddPrimorial 4) 3063 1402 :=
  upper_base 3063 10 wheel_upper_18

theorem upper_5_3063 : Upper (oddPrimorial 5) 3063 1277 :=
  upper_step 4 11 3063 1402 125
    (by decide) prime_4 upper_4_3063 lower_4_278

theorem upper_6_3063 : Upper (oddPrimorial 6) 3063 1183 :=
  upper_step 5 13 3063 1277 94
    (by decide) prime_5 upper_5_3063 lower_5_235

theorem upper_7_3063 : Upper (oddPrimorial 7) 3063 1120 :=
  upper_step 6 17 3063 1183 63
    (by decide) prime_6 upper_6_3063 lower_6_180

theorem upper_8_3063 : Upper (oddPrimorial 8) 3063 1069 :=
  upper_step 7 19 3063 1120 51
    (by decide) prime_7 upper_7_3063 lower_7_161

theorem upper_9_3063 : Upper (oddPrimorial 9) 3063 1034 :=
  upper_step 8 23 3063 1069 35
    (by decide) prime_8 upper_8_3063 lower_8_133

theorem upper_10_3063 : Upper (oddPrimorial 10) 3063 1011 :=
  upper_step 9 29 3063 1034 23
    (by decide) prime_9 upper_9_3063 lower_9_105

theorem upper_11_3063 : Upper (oddPrimorial 11) 3063 994 :=
  upper_step 10 31 3063 1011 17
    (by decide) prime_10 upper_10_3063 lower_10_98

theorem upper_12_3063 : Upper (oddPrimorial 12) 3063 983 :=
  upper_step 11 37 3063 994 11
    (by decide) prime_11 upper_11_3063 lower_11_82

theorem upper_13_3063 : Upper (oddPrimorial 13) 3063 976 :=
  upper_step 12 41 3063 983 7
    (by decide) prime_12 upper_12_3063 lower_12_74

theorem upper_14_3063 : Upper (oddPrimorial 14) 3063 972 :=
  upper_step 13 43 3063 976 4
    (by decide) prime_13 upper_13_3063 lower_13_71

theorem upper_15_3063 : Upper (oddPrimorial 15) 3063 970 :=
  upper_step 14 47 3063 972 2
    (by decide) prime_14 upper_14_3063 lower_14_65

theorem upper_16_3063 : Upper (oddPrimorial 16) 3063 970 :=
  upper_step 15 53 3063 970 0
    (by decide) prime_15 upper_15_3063 (lower_trivial (oddPrimorial 15) 57)

theorem upper_17_3063 : Upper (oddPrimorial 17) 3063 970 :=
  upper_step 16 59 3063 970 0
    (by decide) prime_16 upper_16_3063 (lower_trivial (oddPrimorial 16) 51)

theorem upper_18_3063 : Upper (oddPrimorial 18) 3063 970 :=
  upper_step 17 61 3063 970 0
    (by decide) prime_17 upper_17_3063 (lower_trivial (oddPrimorial 17) 50)

theorem upper_19_3063 : Upper (oddPrimorial 19) 3063 970 :=
  upper_step 18 67 3063 970 0
    (by decide) prime_18 upper_18_3063 (lower_trivial (oddPrimorial 18) 45)

theorem upper_20_3063 : Upper (oddPrimorial 20) 3063 970 :=
  upper_step 19 71 3063 970 0
    (by decide) prime_19 upper_19_3063 (lower_trivial (oddPrimorial 19) 43)

theorem upper_4_3666 : Upper (oddPrimorial 4) 3666 1678 :=
  upper_base 3666 46 wheel_upper_96

theorem upper_5_3666 : Upper (oddPrimorial 5) 3666 1527 :=
  upper_step 4 11 3666 1678 151
    (by decide) prime_4 upper_4_3666 lower_4_333

theorem upper_6_3666 : Upper (oddPrimorial 6) 3666 1414 :=
  upper_step 5 13 3666 1527 113
    (by decide) prime_5 upper_5_3666 lower_5_282

theorem upper_7_3666 : Upper (oddPrimorial 7) 3666 1338 :=
  upper_step 6 17 3666 1414 76
    (by decide) prime_6 upper_6_3666 lower_6_215

theorem upper_8_3666 : Upper (oddPrimorial 8) 3666 1277 :=
  upper_step 7 19 3666 1338 61
    (by decide) prime_7 upper_7_3666 lower_7_192

theorem upper_9_3666 : Upper (oddPrimorial 9) 3666 1233 :=
  upper_step 8 23 3666 1277 44
    (by decide) prime_8 upper_8_3666 lower_8_159

theorem upper_10_3666 : Upper (oddPrimorial 10) 3666 1204 :=
  upper_step 9 29 3666 1233 29
    (by decide) prime_9 upper_9_3666 lower_9_126

theorem upper_11_3666 : Upper (oddPrimorial 11) 3666 1183 :=
  upper_step 10 31 3666 1204 21
    (by decide) prime_10 upper_10_3666 lower_10_118

theorem upper_12_3666 : Upper (oddPrimorial 12) 3666 1168 :=
  upper_step 11 37 3666 1183 15
    (by decide) prime_11 upper_11_3666 lower_11_99

theorem upper_13_3666 : Upper (oddPrimorial 13) 3666 1158 :=
  upper_step 12 41 3666 1168 10
    (by decide) prime_12 upper_12_3666 lower_12_89

theorem upper_14_3666 : Upper (oddPrimorial 14) 3666 1150 :=
  upper_step 13 43 3666 1158 8
    (by decide) prime_13 upper_13_3666 lower_13_85

theorem upper_15_3666 : Upper (oddPrimorial 15) 3666 1146 :=
  upper_step 14 47 3666 1150 4
    (by decide) prime_14 upper_14_3666 lower_14_78

theorem upper_16_3666 : Upper (oddPrimorial 16) 3666 1146 :=
  upper_step 15 53 3666 1146 0
    (by decide) prime_15 upper_15_3666 (lower_trivial (oddPrimorial 15) 69)

theorem upper_17_3666 : Upper (oddPrimorial 17) 3666 1146 :=
  upper_step 16 59 3666 1146 0
    (by decide) prime_16 upper_16_3666 (lower_trivial (oddPrimorial 16) 62)

theorem upper_4_5454 : Upper (oddPrimorial 4) 5454 2495 :=
  upper_base 5454 47 wheel_upper_99

theorem upper_5_5454 : Upper (oddPrimorial 5) 5454 2270 :=
  upper_step 4 11 5454 2495 225
    (by decide) prime_4 upper_4_5454 lower_4_495

theorem upper_6_5454 : Upper (oddPrimorial 6) 5454 2098 :=
  upper_step 5 13 5454 2270 172
    (by decide) prime_5 upper_5_5454 lower_5_419

theorem upper_7_5454 : Upper (oddPrimorial 7) 5454 1981 :=
  upper_step 6 17 5454 2098 117
    (by decide) prime_6 upper_6_5454 lower_6_320

theorem upper_8_5454 : Upper (oddPrimorial 8) 5454 1887 :=
  upper_step 7 19 5454 1981 94
    (by decide) prime_7 upper_7_5454 lower_7_287

theorem upper_9_5454 : Upper (oddPrimorial 9) 5454 1818 :=
  upper_step 8 23 5454 1887 69
    (by decide) prime_8 upper_8_5454 lower_8_237

theorem upper_10_5454 : Upper (oddPrimorial 10) 5454 1771 :=
  upper_step 9 29 5454 1818 47
    (by decide) prime_9 upper_9_5454 lower_9_188

theorem upper_11_5454 : Upper (oddPrimorial 11) 5454 1733 :=
  upper_step 10 31 5454 1771 38
    (by decide) prime_10 upper_10_5454 lower_10_175

theorem upper_12_5454 : Upper (oddPrimorial 12) 5454 1706 :=
  upper_step 11 37 5454 1733 27
    (by decide) prime_11 upper_11_5454 lower_11_147

theorem upper_4_7710 : Upper (oddPrimorial 4) 7710 3526 :=
  upper_base 7710 22 wheel_upper_45

theorem upper_5_7710 : Upper (oddPrimorial 5) 7710 3208 :=
  upper_step 4 11 7710 3526 318
    (by decide) prime_4 upper_4_7710 lower_4_700

theorem upper_6_7710 : Upper (oddPrimorial 6) 7710 2965 :=
  upper_step 5 13 7710 3208 243
    (by decide) prime_5 upper_5_7710 lower_5_593

theorem upper_7_7710 : Upper (oddPrimorial 7) 7710 2797 :=
  upper_step 6 17 7710 2965 168
    (by decide) prime_6 upper_6_7710 lower_6_453

theorem upper_8_7710 : Upper (oddPrimorial 8) 7710 2661 :=
  upper_step 7 19 7710 2797 136
    (by decide) prime_7 upper_7_7710 lower_7_405

theorem upper_9_7710 : Upper (oddPrimorial 9) 7710 2560 :=
  upper_step 8 23 7710 2661 101
    (by decide) prime_8 upper_8_7710 lower_8_335

end JacobsthalH612
