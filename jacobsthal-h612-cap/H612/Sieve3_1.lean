import H612.Sieve2_0
import H612.Sieve2_1
import H612.Sieve2_2
import H612.Sieve2_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_1372 : Upper (oddPrimorial 4) 1372 629 :=
  upper_base 1372 5 wheel_upper_7

theorem upper_5_1372 : Upper (oddPrimorial 5) 1372 574 :=
  upper_step 4 11 1372 629 55
    (by decide) prime_4 upper_4_1372 lower_4_124

theorem upper_6_1372 : Upper (oddPrimorial 6) 1372 532 :=
  upper_step 5 13 1372 574 42
    (by decide) prime_5 upper_5_1372 lower_5_105

theorem upper_7_1372 : Upper (oddPrimorial 7) 1372 507 :=
  upper_step 6 17 1372 532 25
    (by decide) prime_6 upper_6_1372 lower_6_80

theorem upper_8_1372 : Upper (oddPrimorial 8) 1372 489 :=
  upper_step 7 19 1372 507 18
    (by decide) prime_7 upper_7_1372 lower_7_72

theorem upper_9_1372 : Upper (oddPrimorial 9) 1372 478 :=
  upper_step 8 23 1372 489 11
    (by decide) prime_8 upper_8_1372 lower_8_59

theorem upper_10_1372 : Upper (oddPrimorial 10) 1372 471 :=
  upper_step 9 29 1372 478 7
    (by decide) prime_9 upper_9_1372 lower_9_47

theorem upper_11_1372 : Upper (oddPrimorial 11) 1372 467 :=
  upper_step 10 31 1372 471 4
    (by decide) prime_10 upper_10_1372 lower_10_44

theorem upper_12_1372 : Upper (oddPrimorial 12) 1372 467 :=
  upper_step 11 37 1372 467 0
    (by decide) prime_11 upper_11_1372 (lower_trivial (oddPrimorial 11) 37)

theorem upper_13_1372 : Upper (oddPrimorial 13) 1372 467 :=
  upper_step 12 41 1372 467 0
    (by decide) prime_12 upper_12_1372 (lower_trivial (oddPrimorial 12) 33)

theorem upper_14_1372 : Upper (oddPrimorial 14) 1372 467 :=
  upper_step 13 43 1372 467 0
    (by decide) prime_13 upper_13_1372 (lower_trivial (oddPrimorial 13) 31)

theorem upper_15_1372 : Upper (oddPrimorial 15) 1372 467 :=
  upper_step 14 47 1372 467 0
    (by decide) prime_14 upper_14_1372 (lower_trivial (oddPrimorial 14) 29)

theorem upper_16_1372 : Upper (oddPrimorial 16) 1372 467 :=
  upper_step 15 53 1372 467 0
    (by decide) prime_15 upper_15_1372 (lower_trivial (oddPrimorial 15) 25)

theorem upper_17_1372 : Upper (oddPrimorial 17) 1372 467 :=
  upper_step 16 59 1372 467 0
    (by decide) prime_16 upper_16_1372 (lower_trivial (oddPrimorial 16) 23)

theorem upper_18_1372 : Upper (oddPrimorial 18) 1372 467 :=
  upper_step 17 61 1372 467 0
    (by decide) prime_17 upper_17_1372 (lower_trivial (oddPrimorial 17) 22)

theorem upper_19_1372 : Upper (oddPrimorial 19) 1372 467 :=
  upper_step 18 67 1372 467 0
    (by decide) prime_18 upper_18_1372 (lower_trivial (oddPrimorial 18) 20)

theorem upper_20_1372 : Upper (oddPrimorial 20) 1372 467 :=
  upper_step 19 71 1372 467 0
    (by decide) prime_19 upper_19_1372 (lower_trivial (oddPrimorial 19) 19)

theorem upper_21_1372 : Upper (oddPrimorial 21) 1372 467 :=
  upper_step 20 73 1372 467 0
    (by decide) prime_20 upper_20_1372 (lower_trivial (oddPrimorial 20) 18)

theorem upper_22_1372 : Upper (oddPrimorial 22) 1372 467 :=
  upper_step 21 79 1372 467 0
    (by decide) prime_21 upper_21_1372 (lower_trivial (oddPrimorial 21) 17)

theorem upper_23_1372 : Upper (oddPrimorial 23) 1372 467 :=
  upper_step 22 83 1372 467 0
    (by decide) prime_22 upper_22_1372 (lower_trivial (oddPrimorial 22) 16)

theorem upper_24_1372 : Upper (oddPrimorial 24) 1372 467 :=
  upper_step 23 89 1372 467 0
    (by decide) prime_23 upper_23_1372 (lower_trivial (oddPrimorial 23) 15)

theorem upper_25_1372 : Upper (oddPrimorial 25) 1372 467 :=
  upper_step 24 97 1372 467 0
    (by decide) prime_24 upper_24_1372 (lower_trivial (oddPrimorial 24) 14)

theorem upper_26_1372 : Upper (oddPrimorial 26) 1372 467 :=
  upper_step 25 101 1372 467 0
    (by decide) prime_25 upper_25_1372 (lower_trivial (oddPrimorial 25) 13)

theorem upper_27_1372 : Upper (oddPrimorial 27) 1372 467 :=
  upper_step 26 103 1372 467 0
    (by decide) prime_26 upper_26_1372 (lower_trivial (oddPrimorial 26) 13)

theorem upper_28_1372 : Upper (oddPrimorial 28) 1372 467 :=
  upper_step 27 107 1372 467 0
    (by decide) prime_27 upper_27_1372 (lower_trivial (oddPrimorial 27) 12)

theorem upper_29_1372 : Upper (oddPrimorial 29) 1372 467 :=
  upper_step 28 109 1372 467 0
    (by decide) prime_28 upper_28_1372 (lower_trivial (oddPrimorial 28) 12)

theorem upper_30_1372 : Upper (oddPrimorial 30) 1372 467 :=
  upper_step 29 113 1372 467 0
    (by decide) prime_29 upper_29_1372 (lower_trivial (oddPrimorial 29) 12)

theorem upper_31_1372 : Upper (oddPrimorial 31) 1372 467 :=
  upper_step 30 127 1372 467 0
    (by decide) prime_30 upper_30_1372 (lower_trivial (oddPrimorial 30) 10)

theorem upper_32_1372 : Upper (oddPrimorial 32) 1372 467 :=
  upper_step 31 131 1372 467 0
    (by decide) prime_31 upper_31_1372 (lower_trivial (oddPrimorial 31) 10)

theorem upper_33_1372 : Upper (oddPrimorial 33) 1372 467 :=
  upper_step 32 137 1372 467 0
    (by decide) prime_32 upper_32_1372 (lower_trivial (oddPrimorial 32) 10)

theorem upper_34_1372 : Upper (oddPrimorial 34) 1372 467 :=
  upper_step 33 139 1372 467 0
    (by decide) prime_33 upper_33_1372 (lower_trivial (oddPrimorial 33) 9)

theorem upper_35_1372 : Upper (oddPrimorial 35) 1372 467 :=
  upper_step 34 149 1372 467 0
    (by decide) prime_34 upper_34_1372 (lower_trivial (oddPrimorial 34) 9)

theorem upper_36_1372 : Upper (oddPrimorial 36) 1372 467 :=
  upper_step 35 151 1372 467 0
    (by decide) prime_35 upper_35_1372 (lower_trivial (oddPrimorial 35) 9)

theorem upper_37_1372 : Upper (oddPrimorial 37) 1372 467 :=
  upper_step 36 157 1372 467 0
    (by decide) prime_36 upper_36_1372 (lower_trivial (oddPrimorial 36) 8)

theorem upper_4_1632 : Upper (oddPrimorial 4) 1632 747 :=
  upper_base 1632 27 wheel_upper_57

theorem upper_5_1632 : Upper (oddPrimorial 5) 1632 681 :=
  upper_step 4 11 1632 747 66
    (by decide) prime_4 upper_4_1632 lower_4_148

theorem upper_6_1632 : Upper (oddPrimorial 6) 1632 632 :=
  upper_step 5 13 1632 681 49
    (by decide) prime_5 upper_5_1632 lower_5_125

theorem upper_7_1632 : Upper (oddPrimorial 7) 1632 601 :=
  upper_step 6 17 1632 632 31
    (by decide) prime_6 upper_6_1632 lower_6_96

theorem upper_8_1632 : Upper (oddPrimorial 8) 1632 578 :=
  upper_step 7 19 1632 601 23
    (by decide) prime_7 upper_7_1632 lower_7_85

theorem upper_9_1632 : Upper (oddPrimorial 9) 1632 564 :=
  upper_step 8 23 1632 578 14
    (by decide) prime_8 upper_8_1632 lower_8_70

theorem upper_10_1632 : Upper (oddPrimorial 10) 1632 555 :=
  upper_step 9 29 1632 564 9
    (by decide) prime_9 upper_9_1632 lower_9_56

theorem upper_11_1632 : Upper (oddPrimorial 11) 1632 549 :=
  upper_step 10 31 1632 555 6
    (by decide) prime_10 upper_10_1632 lower_10_52

theorem upper_12_1632 : Upper (oddPrimorial 12) 1632 547 :=
  upper_step 11 37 1632 549 2
    (by decide) prime_11 upper_11_1632 lower_11_44

theorem upper_13_1632 : Upper (oddPrimorial 13) 1632 547 :=
  upper_step 12 41 1632 547 0
    (by decide) prime_12 upper_12_1632 (lower_trivial (oddPrimorial 12) 39)

theorem upper_14_1632 : Upper (oddPrimorial 14) 1632 547 :=
  upper_step 13 43 1632 547 0
    (by decide) prime_13 upper_13_1632 (lower_trivial (oddPrimorial 13) 37)

theorem upper_15_1632 : Upper (oddPrimorial 15) 1632 547 :=
  upper_step 14 47 1632 547 0
    (by decide) prime_14 upper_14_1632 (lower_trivial (oddPrimorial 14) 34)

theorem upper_16_1632 : Upper (oddPrimorial 16) 1632 547 :=
  upper_step 15 53 1632 547 0
    (by decide) prime_15 upper_15_1632 (lower_trivial (oddPrimorial 15) 30)

theorem upper_17_1632 : Upper (oddPrimorial 17) 1632 547 :=
  upper_step 16 59 1632 547 0
    (by decide) prime_16 upper_16_1632 (lower_trivial (oddPrimorial 16) 27)

theorem upper_18_1632 : Upper (oddPrimorial 18) 1632 547 :=
  upper_step 17 61 1632 547 0
    (by decide) prime_17 upper_17_1632 (lower_trivial (oddPrimorial 17) 26)

theorem upper_19_1632 : Upper (oddPrimorial 19) 1632 547 :=
  upper_step 18 67 1632 547 0
    (by decide) prime_18 upper_18_1632 (lower_trivial (oddPrimorial 18) 24)

theorem upper_20_1632 : Upper (oddPrimorial 20) 1632 547 :=
  upper_step 19 71 1632 547 0
    (by decide) prime_19 upper_19_1632 (lower_trivial (oddPrimorial 19) 22)

theorem upper_21_1632 : Upper (oddPrimorial 21) 1632 547 :=
  upper_step 20 73 1632 547 0
    (by decide) prime_20 upper_20_1632 (lower_trivial (oddPrimorial 20) 22)

theorem upper_22_1632 : Upper (oddPrimorial 22) 1632 547 :=
  upper_step 21 79 1632 547 0
    (by decide) prime_21 upper_21_1632 (lower_trivial (oddPrimorial 21) 20)

theorem upper_23_1632 : Upper (oddPrimorial 23) 1632 547 :=
  upper_step 22 83 1632 547 0
    (by decide) prime_22 upper_22_1632 (lower_trivial (oddPrimorial 22) 19)

theorem upper_24_1632 : Upper (oddPrimorial 24) 1632 547 :=
  upper_step 23 89 1632 547 0
    (by decide) prime_23 upper_23_1632 (lower_trivial (oddPrimorial 23) 18)

theorem upper_25_1632 : Upper (oddPrimorial 25) 1632 547 :=
  upper_step 24 97 1632 547 0
    (by decide) prime_24 upper_24_1632 (lower_trivial (oddPrimorial 24) 16)

theorem upper_26_1632 : Upper (oddPrimorial 26) 1632 547 :=
  upper_step 25 101 1632 547 0
    (by decide) prime_25 upper_25_1632 (lower_trivial (oddPrimorial 25) 16)

theorem upper_27_1632 : Upper (oddPrimorial 27) 1632 547 :=
  upper_step 26 103 1632 547 0
    (by decide) prime_26 upper_26_1632 (lower_trivial (oddPrimorial 26) 15)

theorem upper_28_1632 : Upper (oddPrimorial 28) 1632 547 :=
  upper_step 27 107 1632 547 0
    (by decide) prime_27 upper_27_1632 (lower_trivial (oddPrimorial 27) 15)

theorem upper_29_1632 : Upper (oddPrimorial 29) 1632 547 :=
  upper_step 28 109 1632 547 0
    (by decide) prime_28 upper_28_1632 (lower_trivial (oddPrimorial 28) 14)

theorem upper_30_1632 : Upper (oddPrimorial 30) 1632 547 :=
  upper_step 29 113 1632 547 0
    (by decide) prime_29 upper_29_1632 (lower_trivial (oddPrimorial 29) 14)

theorem upper_31_1632 : Upper (oddPrimorial 31) 1632 547 :=
  upper_step 30 127 1632 547 0
    (by decide) prime_30 upper_30_1632 (lower_trivial (oddPrimorial 30) 12)

theorem upper_32_1632 : Upper (oddPrimorial 32) 1632 547 :=
  upper_step 31 131 1632 547 0
    (by decide) prime_31 upper_31_1632 (lower_trivial (oddPrimorial 31) 12)

theorem upper_4_1979 : Upper (oddPrimorial 4) 1979 906 :=
  upper_base 1979 42 wheel_upper_89

theorem upper_5_1979 : Upper (oddPrimorial 5) 1979 826 :=
  upper_step 4 11 1979 906 80
    (by decide) prime_4 upper_4_1979 lower_4_179

theorem upper_6_1979 : Upper (oddPrimorial 6) 1979 766 :=
  upper_step 5 13 1979 826 60
    (by decide) prime_5 upper_5_1979 lower_5_152

theorem upper_7_1979 : Upper (oddPrimorial 7) 1979 728 :=
  upper_step 6 17 1979 766 38
    (by decide) prime_6 upper_6_1979 lower_6_116

theorem upper_8_1979 : Upper (oddPrimorial 8) 1979 697 :=
  upper_step 7 19 1979 728 31
    (by decide) prime_7 upper_7_1979 lower_7_104

theorem upper_9_1979 : Upper (oddPrimorial 9) 1979 678 :=
  upper_step 8 23 1979 697 19
    (by decide) prime_8 upper_8_1979 lower_8_86

theorem upper_10_1979 : Upper (oddPrimorial 10) 1979 666 :=
  upper_step 9 29 1979 678 12
    (by decide) prime_9 upper_9_1979 lower_9_68

theorem upper_11_1979 : Upper (oddPrimorial 11) 1979 656 :=
  upper_step 10 31 1979 666 10
    (by decide) prime_10 upper_10_1979 lower_10_63

theorem upper_12_1979 : Upper (oddPrimorial 12) 1979 653 :=
  upper_step 11 37 1979 656 3
    (by decide) prime_11 upper_11_1979 lower_11_53

theorem upper_13_1979 : Upper (oddPrimorial 13) 1979 651 :=
  upper_step 12 41 1979 653 2
    (by decide) prime_12 upper_12_1979 lower_12_48

theorem upper_14_1979 : Upper (oddPrimorial 14) 1979 651 :=
  upper_step 13 43 1979 651 0
    (by decide) prime_13 upper_13_1979 (lower_trivial (oddPrimorial 13) 46)

theorem upper_15_1979 : Upper (oddPrimorial 15) 1979 651 :=
  upper_step 14 47 1979 651 0
    (by decide) prime_14 upper_14_1979 (lower_trivial (oddPrimorial 14) 42)

theorem upper_16_1979 : Upper (oddPrimorial 16) 1979 651 :=
  upper_step 15 53 1979 651 0
    (by decide) prime_15 upper_15_1979 (lower_trivial (oddPrimorial 15) 37)

theorem upper_17_1979 : Upper (oddPrimorial 17) 1979 651 :=
  upper_step 16 59 1979 651 0
    (by decide) prime_16 upper_16_1979 (lower_trivial (oddPrimorial 16) 33)

theorem upper_18_1979 : Upper (oddPrimorial 18) 1979 651 :=
  upper_step 17 61 1979 651 0
    (by decide) prime_17 upper_17_1979 (lower_trivial (oddPrimorial 17) 32)

theorem upper_19_1979 : Upper (oddPrimorial 19) 1979 651 :=
  upper_step 18 67 1979 651 0
    (by decide) prime_18 upper_18_1979 (lower_trivial (oddPrimorial 18) 29)

theorem upper_20_1979 : Upper (oddPrimorial 20) 1979 651 :=
  upper_step 19 71 1979 651 0
    (by decide) prime_19 upper_19_1979 (lower_trivial (oddPrimorial 19) 27)

theorem upper_21_1979 : Upper (oddPrimorial 21) 1979 651 :=
  upper_step 20 73 1979 651 0
    (by decide) prime_20 upper_20_1979 (lower_trivial (oddPrimorial 20) 27)

theorem upper_22_1979 : Upper (oddPrimorial 22) 1979 651 :=
  upper_step 21 79 1979 651 0
    (by decide) prime_21 upper_21_1979 (lower_trivial (oddPrimorial 21) 25)

theorem upper_23_1979 : Upper (oddPrimorial 23) 1979 651 :=
  upper_step 22 83 1979 651 0
    (by decide) prime_22 upper_22_1979 (lower_trivial (oddPrimorial 22) 23)

theorem upper_24_1979 : Upper (oddPrimorial 24) 1979 651 :=
  upper_step 23 89 1979 651 0
    (by decide) prime_23 upper_23_1979 (lower_trivial (oddPrimorial 23) 22)

theorem upper_25_1979 : Upper (oddPrimorial 25) 1979 651 :=
  upper_step 24 97 1979 651 0
    (by decide) prime_24 upper_24_1979 (lower_trivial (oddPrimorial 24) 20)

theorem upper_26_1979 : Upper (oddPrimorial 26) 1979 651 :=
  upper_step 25 101 1979 651 0
    (by decide) prime_25 upper_25_1979 (lower_trivial (oddPrimorial 25) 19)

theorem upper_27_1979 : Upper (oddPrimorial 27) 1979 651 :=
  upper_step 26 103 1979 651 0
    (by decide) prime_26 upper_26_1979 (lower_trivial (oddPrimorial 26) 19)

theorem upper_28_1979 : Upper (oddPrimorial 28) 1979 651 :=
  upper_step 27 107 1979 651 0
    (by decide) prime_27 upper_27_1979 (lower_trivial (oddPrimorial 27) 18)

theorem upper_29_1979 : Upper (oddPrimorial 29) 1979 651 :=
  upper_step 28 109 1979 651 0
    (by decide) prime_28 upper_28_1979 (lower_trivial (oddPrimorial 28) 18)

theorem upper_4_2305 : Upper (oddPrimorial 4) 2305 1055 :=
  upper_base 2305 47 wheel_upper_100

theorem upper_5_2305 : Upper (oddPrimorial 5) 2305 960 :=
  upper_step 4 11 2305 1055 95
    (by decide) prime_4 upper_4_2305 lower_4_209

theorem upper_6_2305 : Upper (oddPrimorial 6) 2305 891 :=
  upper_step 5 13 2305 960 69
    (by decide) prime_5 upper_5_2305 lower_5_177

theorem upper_7_2305 : Upper (oddPrimorial 7) 2305 845 :=
  upper_step 6 17 2305 891 46
    (by decide) prime_6 upper_6_2305 lower_6_135

theorem upper_8_2305 : Upper (oddPrimorial 8) 2305 809 :=
  upper_step 7 19 2305 845 36
    (by decide) prime_7 upper_7_2305 lower_7_121

theorem upper_9_2305 : Upper (oddPrimorial 9) 2305 784 :=
  upper_step 8 23 2305 809 25
    (by decide) prime_8 upper_8_2305 lower_8_100

theorem upper_10_2305 : Upper (oddPrimorial 10) 2305 771 :=
  upper_step 9 29 2305 784 13
    (by decide) prime_9 upper_9_2305 lower_9_79

theorem upper_11_2305 : Upper (oddPrimorial 11) 2305 760 :=
  upper_step 10 31 2305 771 11
    (by decide) prime_10 upper_10_2305 lower_10_74

theorem upper_12_2305 : Upper (oddPrimorial 12) 2305 753 :=
  upper_step 11 37 2305 760 7
    (by decide) prime_11 upper_11_2305 lower_11_62

theorem upper_13_2305 : Upper (oddPrimorial 13) 2305 750 :=
  upper_step 12 41 2305 753 3
    (by decide) prime_12 upper_12_2305 lower_12_56

theorem upper_14_2305 : Upper (oddPrimorial 14) 2305 750 :=
  upper_step 13 43 2305 750 0
    (by decide) prime_13 upper_13_2305 (lower_trivial (oddPrimorial 13) 53)

theorem upper_15_2305 : Upper (oddPrimorial 15) 2305 750 :=
  upper_step 14 47 2305 750 0
    (by decide) prime_14 upper_14_2305 (lower_trivial (oddPrimorial 14) 49)

theorem upper_16_2305 : Upper (oddPrimorial 16) 2305 750 :=
  upper_step 15 53 2305 750 0
    (by decide) prime_15 upper_15_2305 (lower_trivial (oddPrimorial 15) 43)

theorem upper_17_2305 : Upper (oddPrimorial 17) 2305 750 :=
  upper_step 16 59 2305 750 0
    (by decide) prime_16 upper_16_2305 (lower_trivial (oddPrimorial 16) 39)

theorem upper_18_2305 : Upper (oddPrimorial 18) 2305 750 :=
  upper_step 17 61 2305 750 0
    (by decide) prime_17 upper_17_2305 (lower_trivial (oddPrimorial 17) 37)

theorem upper_19_2305 : Upper (oddPrimorial 19) 2305 750 :=
  upper_step 18 67 2305 750 0
    (by decide) prime_18 upper_18_2305 (lower_trivial (oddPrimorial 18) 34)

theorem upper_20_2305 : Upper (oddPrimorial 20) 2305 750 :=
  upper_step 19 71 2305 750 0
    (by decide) prime_19 upper_19_2305 (lower_trivial (oddPrimorial 19) 32)

theorem upper_21_2305 : Upper (oddPrimorial 21) 2305 750 :=
  upper_step 20 73 2305 750 0
    (by decide) prime_20 upper_20_2305 (lower_trivial (oddPrimorial 20) 31)

theorem upper_22_2305 : Upper (oddPrimorial 22) 2305 750 :=
  upper_step 21 79 2305 750 0
    (by decide) prime_21 upper_21_2305 (lower_trivial (oddPrimorial 21) 29)

theorem upper_23_2305 : Upper (oddPrimorial 23) 2305 750 :=
  upper_step 22 83 2305 750 0
    (by decide) prime_22 upper_22_2305 (lower_trivial (oddPrimorial 22) 27)

theorem upper_24_2305 : Upper (oddPrimorial 24) 2305 750 :=
  upper_step 23 89 2305 750 0
    (by decide) prime_23 upper_23_2305 (lower_trivial (oddPrimorial 23) 25)

theorem upper_4_2831 : Upper (oddPrimorial 4) 2831 1296 :=
  upper_base 2831 48 wheel_upper_101

theorem upper_5_2831 : Upper (oddPrimorial 5) 2831 1180 :=
  upper_step 4 11 2831 1296 116
    (by decide) prime_4 upper_4_2831 lower_4_257

theorem upper_6_2831 : Upper (oddPrimorial 6) 2831 1093 :=
  upper_step 5 13 2831 1180 87
    (by decide) prime_5 upper_5_2831 lower_5_217

theorem upper_7_2831 : Upper (oddPrimorial 7) 2831 1035 :=
  upper_step 6 17 2831 1093 58
    (by decide) prime_6 upper_6_2831 lower_6_166

theorem upper_8_2831 : Upper (oddPrimorial 8) 2831 990 :=
  upper_step 7 19 2831 1035 45
    (by decide) prime_7 upper_7_2831 lower_7_149

theorem upper_9_2831 : Upper (oddPrimorial 9) 2831 958 :=
  upper_step 8 23 2831 990 32
    (by decide) prime_8 upper_8_2831 lower_8_123

theorem upper_10_2831 : Upper (oddPrimorial 10) 2831 938 :=
  upper_step 9 29 2831 958 20
    (by decide) prime_9 upper_9_2831 lower_9_97

theorem upper_11_2831 : Upper (oddPrimorial 11) 2831 923 :=
  upper_step 10 31 2831 938 15
    (by decide) prime_10 upper_10_2831 lower_10_91

theorem upper_12_2831 : Upper (oddPrimorial 12) 2831 913 :=
  upper_step 11 37 2831 923 10
    (by decide) prime_11 upper_11_2831 lower_11_76

theorem upper_13_2831 : Upper (oddPrimorial 13) 2831 907 :=
  upper_step 12 41 2831 913 6
    (by decide) prime_12 upper_12_2831 lower_12_69

theorem upper_14_2831 : Upper (oddPrimorial 14) 2831 903 :=
  upper_step 13 43 2831 907 4
    (by decide) prime_13 upper_13_2831 lower_13_65

theorem upper_15_2831 : Upper (oddPrimorial 15) 2831 903 :=
  upper_step 14 47 2831 903 0
    (by decide) prime_14 upper_14_2831 (lower_trivial (oddPrimorial 14) 60)

theorem upper_16_2831 : Upper (oddPrimorial 16) 2831 903 :=
  upper_step 15 53 2831 903 0
    (by decide) prime_15 upper_15_2831 (lower_trivial (oddPrimorial 15) 53)

theorem upper_17_2831 : Upper (oddPrimorial 17) 2831 903 :=
  upper_step 16 59 2831 903 0
    (by decide) prime_16 upper_16_2831 (lower_trivial (oddPrimorial 16) 47)

theorem upper_18_2831 : Upper (oddPrimorial 18) 2831 903 :=
  upper_step 17 61 2831 903 0
    (by decide) prime_17 upper_17_2831 (lower_trivial (oddPrimorial 17) 46)

theorem upper_19_2831 : Upper (oddPrimorial 19) 2831 903 :=
  upper_step 18 67 2831 903 0
    (by decide) prime_18 upper_18_2831 (lower_trivial (oddPrimorial 18) 42)

theorem upper_20_2831 : Upper (oddPrimorial 20) 2831 903 :=
  upper_step 19 71 2831 903 0
    (by decide) prime_19 upper_19_2831 (lower_trivial (oddPrimorial 19) 39)

theorem upper_21_2831 : Upper (oddPrimorial 21) 2831 903 :=
  upper_step 20 73 2831 903 0
    (by decide) prime_20 upper_20_2831 (lower_trivial (oddPrimorial 20) 38)

theorem upper_4_3790 : Upper (oddPrimorial 4) 3790 1734 :=
  upper_base 3790 6 wheel_upper_10

theorem upper_5_3790 : Upper (oddPrimorial 5) 3790 1578 :=
  upper_step 4 11 3790 1734 156
    (by decide) prime_4 upper_4_3790 lower_4_344

theorem upper_6_3790 : Upper (oddPrimorial 6) 3790 1460 :=
  upper_step 5 13 3790 1578 118
    (by decide) prime_5 upper_5_3790 lower_5_291

theorem upper_7_3790 : Upper (oddPrimorial 7) 3790 1381 :=
  upper_step 6 17 3790 1460 79
    (by decide) prime_6 upper_6_3790 lower_6_222

theorem upper_8_3790 : Upper (oddPrimorial 8) 3790 1319 :=
  upper_step 7 19 3790 1381 62
    (by decide) prime_7 upper_7_3790 lower_7_199

theorem upper_9_3790 : Upper (oddPrimorial 9) 3790 1273 :=
  upper_step 8 23 3790 1319 46
    (by decide) prime_8 upper_8_3790 lower_8_164

theorem upper_10_3790 : Upper (oddPrimorial 10) 3790 1242 :=
  upper_step 9 29 3790 1273 31
    (by decide) prime_9 upper_9_3790 lower_9_130

theorem upper_11_3790 : Upper (oddPrimorial 11) 3790 1219 :=
  upper_step 10 31 3790 1242 23
    (by decide) prime_10 upper_10_3790 lower_10_122

theorem upper_12_3790 : Upper (oddPrimorial 12) 3790 1202 :=
  upper_step 11 37 3790 1219 17
    (by decide) prime_11 upper_11_3790 lower_11_102

theorem upper_13_3790 : Upper (oddPrimorial 13) 3790 1190 :=
  upper_step 12 41 3790 1202 12
    (by decide) prime_12 upper_12_3790 lower_12_92

theorem upper_14_3790 : Upper (oddPrimorial 14) 3790 1182 :=
  upper_step 13 43 3790 1190 8
    (by decide) prime_13 upper_13_3790 lower_13_88

theorem upper_15_3790 : Upper (oddPrimorial 15) 3790 1178 :=
  upper_step 14 47 3790 1182 4
    (by decide) prime_14 upper_14_3790 lower_14_80

theorem upper_16_3790 : Upper (oddPrimorial 16) 3790 1178 :=
  upper_step 15 53 3790 1178 0
    (by decide) prime_15 upper_15_3790 (lower_trivial (oddPrimorial 15) 71)

theorem upper_4_5200 : Upper (oddPrimorial 4) 5200 2379 :=
  upper_base 5200 27 wheel_upper_55

theorem upper_5_5200 : Upper (oddPrimorial 5) 5200 2165 :=
  upper_step 4 11 5200 2379 214
    (by decide) prime_4 upper_4_5200 lower_4_472

theorem upper_6_5200 : Upper (oddPrimorial 6) 5200 2003 :=
  upper_step 5 13 5200 2165 162
    (by decide) prime_5 upper_5_5200 lower_5_400

theorem upper_7_5200 : Upper (oddPrimorial 7) 5200 1891 :=
  upper_step 6 17 5200 2003 112
    (by decide) prime_6 upper_6_5200 lower_6_305

theorem upper_8_5200 : Upper (oddPrimorial 8) 5200 1801 :=
  upper_step 7 19 5200 1891 90
    (by decide) prime_7 upper_7_5200 lower_7_273

theorem upper_9_5200 : Upper (oddPrimorial 9) 5200 1735 :=
  upper_step 8 23 5200 1801 66
    (by decide) prime_8 upper_8_5200 lower_8_226

theorem upper_10_5200 : Upper (oddPrimorial 10) 5200 1691 :=
  upper_step 9 29 5200 1735 44
    (by decide) prime_9 upper_9_5200 lower_9_179

theorem upper_11_5200 : Upper (oddPrimorial 11) 5200 1653 :=
  upper_step 10 31 5200 1691 38
    (by decide) prime_10 upper_10_5200 lower_10_167

theorem upper_12_5200 : Upper (oddPrimorial 12) 5200 1628 :=
  upper_step 11 37 5200 1653 25
    (by decide) prime_11 upper_11_5200 lower_11_140

theorem upper_13_5200 : Upper (oddPrimorial 13) 5200 1610 :=
  upper_step 12 41 5200 1628 18
    (by decide) prime_12 upper_12_5200 lower_12_126

theorem upper_4_9721 : Upper (oddPrimorial 4) 9721 4446 :=
  upper_base 9721 30 wheel_upper_61

theorem upper_5_9721 : Upper (oddPrimorial 5) 9721 4044 :=
  upper_step 4 11 9721 4446 402
    (by decide) prime_4 upper_4_9721 lower_4_883

theorem upper_6_9721 : Upper (oddPrimorial 6) 9721 3737 :=
  upper_step 5 13 9721 4044 307
    (by decide) prime_5 upper_5_9721 lower_5_747

theorem upper_7_9721 : Upper (oddPrimorial 7) 9721 3526 :=
  upper_step 6 17 9721 3737 211
    (by decide) prime_6 upper_6_9721 lower_6_571

theorem upper_8_9721 : Upper (oddPrimorial 8) 9721 3353 :=
  upper_step 7 19 9721 3526 173
    (by decide) prime_7 upper_7_9721 lower_7_511

theorem lower_4_1563 : Lower (oddPrimorial 4) 1563 713 :=
  lower_base 1563 41 wheel_lower_93

end JacobsthalH612
