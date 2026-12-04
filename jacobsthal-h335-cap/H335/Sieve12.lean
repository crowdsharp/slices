import H335.Sieve11


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_16_73 : Upper (oddPrimorial 16) 73 31 :=
  upper_step 15 53 73 31 0
    (by decide) prime_15 upper_15_73 lower_15_1

theorem upper_17_73 : Upper (oddPrimorial 17) 73 31 :=
  upper_step 16 59 73 31 0
    (by decide) prime_16 upper_16_73 lower_16_1

theorem upper_18_73 : Upper (oddPrimorial 18) 73 31 :=
  upper_step 17 61 73 31 0
    (by decide) prime_17 upper_17_73 lower_17_1

theorem upper_19_73 : Upper (oddPrimorial 19) 73 31 :=
  upper_step 18 67 73 31 0
    (by decide) prime_18 upper_18_73 lower_18_1

theorem upper_20_73 : Upper (oddPrimorial 20) 73 31 :=
  upper_step 19 71 73 31 0
    (by decide) prime_19 upper_19_73 lower_19_1

theorem upper_21_73 : Upper (oddPrimorial 21) 73 31 :=
  upper_step 20 73 73 31 0
    (by decide) prime_20 upper_20_73 lower_20_1

theorem upper_114_73 : Upper (oddPrimorial 114) 73 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 114 by decide)) upper_21_73

theorem lower_115_45831 : Lower (oddPrimorial 115) 45831 3991 :=
  lower_step 114 631 45831 4022 31
    (by decide) prime_114 lower_114_45831 upper_114_73

theorem upper_6_72 : Upper (oddPrimorial 6) 72 31 :=
  upper_base 72 31 wheel_upper_72

theorem upper_7_72 : Upper (oddPrimorial 7) 72 31 :=
  upper_step 6 17 72 31 0
    (by decide) prime_6 upper_6_72 lower_6_4

theorem upper_8_72 : Upper (oddPrimorial 8) 72 31 :=
  upper_step 7 19 72 31 0
    (by decide) prime_7 upper_7_72 lower_7_3

theorem upper_9_72 : Upper (oddPrimorial 9) 72 31 :=
  upper_step 8 23 72 31 0
    (by decide) prime_8 upper_8_72 lower_8_3

theorem upper_10_72 : Upper (oddPrimorial 10) 72 31 :=
  upper_step 9 29 72 31 0
    (by decide) prime_9 upper_9_72 lower_9_2

theorem upper_11_72 : Upper (oddPrimorial 11) 72 31 :=
  upper_step 10 31 72 31 0
    (by decide) prime_10 upper_10_72 lower_10_2

theorem upper_12_72 : Upper (oddPrimorial 12) 72 31 :=
  upper_step 11 37 72 31 0
    (by decide) prime_11 upper_11_72 lower_11_1

theorem upper_13_72 : Upper (oddPrimorial 13) 72 31 :=
  upper_step 12 41 72 31 0
    (by decide) prime_12 upper_12_72 lower_12_1

theorem upper_14_72 : Upper (oddPrimorial 14) 72 31 :=
  upper_step 13 43 72 31 0
    (by decide) prime_13 upper_13_72 lower_13_1

theorem upper_15_72 : Upper (oddPrimorial 15) 72 31 :=
  upper_step 14 47 72 31 0
    (by decide) prime_14 upper_14_72 lower_14_1

theorem upper_16_72 : Upper (oddPrimorial 16) 72 31 :=
  upper_step 15 53 72 31 0
    (by decide) prime_15 upper_15_72 lower_15_1

theorem upper_17_72 : Upper (oddPrimorial 17) 72 31 :=
  upper_step 16 59 72 31 0
    (by decide) prime_16 upper_16_72 lower_16_1

theorem upper_18_72 : Upper (oddPrimorial 18) 72 31 :=
  upper_step 17 61 72 31 0
    (by decide) prime_17 upper_17_72 lower_17_1

theorem upper_19_72 : Upper (oddPrimorial 19) 72 31 :=
  upper_step 18 67 72 31 0
    (by decide) prime_18 upper_18_72 lower_18_1

theorem upper_20_72 : Upper (oddPrimorial 20) 72 31 :=
  upper_step 19 71 72 31 0
    (by decide) prime_19 upper_19_72 lower_19_1

theorem upper_115_72 : Upper (oddPrimorial 115) 72 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 115 by decide)) upper_20_72

theorem lower_116_45831 : Lower (oddPrimorial 116) 45831 3960 :=
  lower_step 115 641 45831 3991 31
    (by decide) prime_115 lower_115_45831 upper_115_72

theorem upper_116_72 : Upper (oddPrimorial 116) 72 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 116 by decide)) upper_20_72

theorem lower_117_45831 : Lower (oddPrimorial 117) 45831 3929 :=
  lower_step 116 643 45831 3960 31
    (by decide) prime_116 lower_116_45831 upper_116_72

theorem upper_6_71 : Upper (oddPrimorial 6) 71 31 :=
  upper_base 71 31 wheel_upper_71

theorem upper_7_71 : Upper (oddPrimorial 7) 71 31 :=
  upper_step 6 17 71 31 0
    (by decide) prime_6 upper_6_71 lower_6_4

theorem upper_8_71 : Upper (oddPrimorial 8) 71 31 :=
  upper_step 7 19 71 31 0
    (by decide) prime_7 upper_7_71 lower_7_3

theorem upper_9_71 : Upper (oddPrimorial 9) 71 31 :=
  upper_step 8 23 71 31 0
    (by decide) prime_8 upper_8_71 lower_8_3

theorem upper_10_71 : Upper (oddPrimorial 10) 71 31 :=
  upper_step 9 29 71 31 0
    (by decide) prime_9 upper_9_71 lower_9_2

theorem upper_11_71 : Upper (oddPrimorial 11) 71 31 :=
  upper_step 10 31 71 31 0
    (by decide) prime_10 upper_10_71 lower_10_2

theorem upper_12_71 : Upper (oddPrimorial 12) 71 31 :=
  upper_step 11 37 71 31 0
    (by decide) prime_11 upper_11_71 lower_11_1

theorem upper_13_71 : Upper (oddPrimorial 13) 71 31 :=
  upper_step 12 41 71 31 0
    (by decide) prime_12 upper_12_71 lower_12_1

theorem upper_14_71 : Upper (oddPrimorial 14) 71 31 :=
  upper_step 13 43 71 31 0
    (by decide) prime_13 upper_13_71 lower_13_1

theorem upper_15_71 : Upper (oddPrimorial 15) 71 31 :=
  upper_step 14 47 71 31 0
    (by decide) prime_14 upper_14_71 lower_14_1

theorem upper_16_71 : Upper (oddPrimorial 16) 71 31 :=
  upper_step 15 53 71 31 0
    (by decide) prime_15 upper_15_71 lower_15_1

theorem upper_17_71 : Upper (oddPrimorial 17) 71 31 :=
  upper_step 16 59 71 31 0
    (by decide) prime_16 upper_16_71 lower_16_1

theorem upper_18_71 : Upper (oddPrimorial 18) 71 31 :=
  upper_step 17 61 71 31 0
    (by decide) prime_17 upper_17_71 lower_17_1

theorem upper_19_71 : Upper (oddPrimorial 19) 71 31 :=
  upper_step 18 67 71 31 0
    (by decide) prime_18 upper_18_71 lower_18_1

theorem upper_20_71 : Upper (oddPrimorial 20) 71 31 :=
  upper_step 19 71 71 31 0
    (by decide) prime_19 upper_19_71 lower_19_1

theorem upper_117_71 : Upper (oddPrimorial 117) 71 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 117 by decide)) upper_20_71

theorem lower_118_45831 : Lower (oddPrimorial 118) 45831 3898 :=
  lower_step 117 647 45831 3929 31
    (by decide) prime_117 lower_117_45831 upper_117_71

theorem upper_118_71 : Upper (oddPrimorial 118) 71 31 :=
  upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 118 by decide)) upper_20_71

theorem lower_119_45831 : Lower (oddPrimorial 119) 45831 3867 :=
  lower_step 118 653 45831 3898 31
    (by decide) prime_118 lower_118_45831 upper_118_71

theorem upper_6_70 : Upper (oddPrimorial 6) 70 30 :=
  upper_base 70 30 wheel_upper_70

theorem upper_7_70 : Upper (oddPrimorial 7) 70 30 :=
  upper_step 6 17 70 30 0
    (by decide) prime_6 upper_6_70 lower_6_4

theorem upper_8_70 : Upper (oddPrimorial 8) 70 30 :=
  upper_step 7 19 70 30 0
    (by decide) prime_7 upper_7_70 lower_7_3

theorem upper_9_70 : Upper (oddPrimorial 9) 70 30 :=
  upper_step 8 23 70 30 0
    (by decide) prime_8 upper_8_70 lower_8_3

theorem upper_10_70 : Upper (oddPrimorial 10) 70 30 :=
  upper_step 9 29 70 30 0
    (by decide) prime_9 upper_9_70 lower_9_2

theorem upper_11_70 : Upper (oddPrimorial 11) 70 30 :=
  upper_step 10 31 70 30 0
    (by decide) prime_10 upper_10_70 lower_10_2

theorem upper_12_70 : Upper (oddPrimorial 12) 70 30 :=
  upper_step 11 37 70 30 0
    (by decide) prime_11 upper_11_70 lower_11_1

theorem upper_13_70 : Upper (oddPrimorial 13) 70 30 :=
  upper_step 12 41 70 30 0
    (by decide) prime_12 upper_12_70 lower_12_1

theorem upper_14_70 : Upper (oddPrimorial 14) 70 30 :=
  upper_step 13 43 70 30 0
    (by decide) prime_13 upper_13_70 lower_13_1

theorem upper_15_70 : Upper (oddPrimorial 15) 70 30 :=
  upper_step 14 47 70 30 0
    (by decide) prime_14 upper_14_70 lower_14_1

theorem upper_16_70 : Upper (oddPrimorial 16) 70 30 :=
  upper_step 15 53 70 30 0
    (by decide) prime_15 upper_15_70 lower_15_1

theorem upper_17_70 : Upper (oddPrimorial 17) 70 30 :=
  upper_step 16 59 70 30 0
    (by decide) prime_16 upper_16_70 lower_16_1

theorem upper_18_70 : Upper (oddPrimorial 18) 70 30 :=
  upper_step 17 61 70 30 0
    (by decide) prime_17 upper_17_70 lower_17_1

theorem upper_19_70 : Upper (oddPrimorial 19) 70 30 :=
  upper_step 18 67 70 30 0
    (by decide) prime_18 upper_18_70 lower_18_1

theorem upper_119_70 : Upper (oddPrimorial 119) 70 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 119 by decide)) upper_19_70

theorem lower_120_45831 : Lower (oddPrimorial 120) 45831 3837 :=
  lower_step 119 659 45831 3867 30
    (by decide) prime_119 lower_119_45831 upper_119_70

theorem upper_120_70 : Upper (oddPrimorial 120) 70 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 120 by decide)) upper_19_70

theorem lower_121_45831 : Lower (oddPrimorial 121) 45831 3807 :=
  lower_step 120 661 45831 3837 30
    (by decide) prime_120 lower_120_45831 upper_120_70

theorem upper_6_69 : Upper (oddPrimorial 6) 69 30 :=
  upper_base 69 30 wheel_upper_69

theorem upper_7_69 : Upper (oddPrimorial 7) 69 30 :=
  upper_step 6 17 69 30 0
    (by decide) prime_6 upper_6_69 lower_6_4

theorem upper_8_69 : Upper (oddPrimorial 8) 69 30 :=
  upper_step 7 19 69 30 0
    (by decide) prime_7 upper_7_69 lower_7_3

theorem upper_9_69 : Upper (oddPrimorial 9) 69 30 :=
  upper_step 8 23 69 30 0
    (by decide) prime_8 upper_8_69 lower_8_3

theorem upper_10_69 : Upper (oddPrimorial 10) 69 30 :=
  upper_step 9 29 69 30 0
    (by decide) prime_9 upper_9_69 lower_9_2

theorem upper_11_69 : Upper (oddPrimorial 11) 69 30 :=
  upper_step 10 31 69 30 0
    (by decide) prime_10 upper_10_69 lower_10_2

theorem upper_12_69 : Upper (oddPrimorial 12) 69 30 :=
  upper_step 11 37 69 30 0
    (by decide) prime_11 upper_11_69 lower_11_1

theorem upper_13_69 : Upper (oddPrimorial 13) 69 30 :=
  upper_step 12 41 69 30 0
    (by decide) prime_12 upper_12_69 lower_12_1

theorem upper_14_69 : Upper (oddPrimorial 14) 69 30 :=
  upper_step 13 43 69 30 0
    (by decide) prime_13 upper_13_69 lower_13_1

theorem upper_15_69 : Upper (oddPrimorial 15) 69 30 :=
  upper_step 14 47 69 30 0
    (by decide) prime_14 upper_14_69 lower_14_1

theorem upper_16_69 : Upper (oddPrimorial 16) 69 30 :=
  upper_step 15 53 69 30 0
    (by decide) prime_15 upper_15_69 lower_15_1

theorem upper_17_69 : Upper (oddPrimorial 17) 69 30 :=
  upper_step 16 59 69 30 0
    (by decide) prime_16 upper_16_69 lower_16_1

theorem upper_18_69 : Upper (oddPrimorial 18) 69 30 :=
  upper_step 17 61 69 30 0
    (by decide) prime_17 upper_17_69 lower_17_1

theorem upper_19_69 : Upper (oddPrimorial 19) 69 30 :=
  upper_step 18 67 69 30 0
    (by decide) prime_18 upper_18_69 lower_18_1

theorem upper_121_69 : Upper (oddPrimorial 121) 69 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 121 by decide)) upper_19_69

theorem lower_122_45831 : Lower (oddPrimorial 122) 45831 3777 :=
  lower_step 121 673 45831 3807 30
    (by decide) prime_121 lower_121_45831 upper_121_69

theorem upper_6_68 : Upper (oddPrimorial 6) 68 30 :=
  upper_base 68 30 wheel_upper_68

theorem upper_7_68 : Upper (oddPrimorial 7) 68 30 :=
  upper_step 6 17 68 30 0
    (by decide) prime_6 upper_6_68 lower_6_4

theorem upper_8_68 : Upper (oddPrimorial 8) 68 30 :=
  upper_step 7 19 68 30 0
    (by decide) prime_7 upper_7_68 lower_7_3

theorem lower_8_2 : Lower (oddPrimorial 8) 2 0 :=
  lower_trivial _ _

theorem upper_9_68 : Upper (oddPrimorial 9) 68 30 :=
  upper_step 8 23 68 30 0
    (by decide) prime_8 upper_8_68 lower_8_2

theorem upper_10_68 : Upper (oddPrimorial 10) 68 30 :=
  upper_step 9 29 68 30 0
    (by decide) prime_9 upper_9_68 lower_9_2

theorem upper_11_68 : Upper (oddPrimorial 11) 68 30 :=
  upper_step 10 31 68 30 0
    (by decide) prime_10 upper_10_68 lower_10_2

theorem upper_12_68 : Upper (oddPrimorial 12) 68 30 :=
  upper_step 11 37 68 30 0
    (by decide) prime_11 upper_11_68 lower_11_1

theorem upper_13_68 : Upper (oddPrimorial 13) 68 30 :=
  upper_step 12 41 68 30 0
    (by decide) prime_12 upper_12_68 lower_12_1

theorem upper_14_68 : Upper (oddPrimorial 14) 68 30 :=
  upper_step 13 43 68 30 0
    (by decide) prime_13 upper_13_68 lower_13_1

theorem upper_15_68 : Upper (oddPrimorial 15) 68 30 :=
  upper_step 14 47 68 30 0
    (by decide) prime_14 upper_14_68 lower_14_1

theorem upper_16_68 : Upper (oddPrimorial 16) 68 30 :=
  upper_step 15 53 68 30 0
    (by decide) prime_15 upper_15_68 lower_15_1

theorem upper_17_68 : Upper (oddPrimorial 17) 68 30 :=
  upper_step 16 59 68 30 0
    (by decide) prime_16 upper_16_68 lower_16_1

theorem upper_18_68 : Upper (oddPrimorial 18) 68 30 :=
  upper_step 17 61 68 30 0
    (by decide) prime_17 upper_17_68 lower_17_1

theorem upper_19_68 : Upper (oddPrimorial 19) 68 30 :=
  upper_step 18 67 68 30 0
    (by decide) prime_18 upper_18_68 lower_18_1

theorem upper_122_68 : Upper (oddPrimorial 122) 68 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 122 by decide)) upper_19_68

theorem lower_123_45831 : Lower (oddPrimorial 123) 45831 3747 :=
  lower_step 122 677 45831 3777 30
    (by decide) prime_122 lower_122_45831 upper_122_68

theorem upper_123_68 : Upper (oddPrimorial 123) 68 30 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 123 by decide)) upper_19_68

theorem lower_124_45831 : Lower (oddPrimorial 124) 45831 3717 :=
  lower_step 123 683 45831 3747 30
    (by decide) prime_123 lower_123_45831 upper_123_68

theorem upper_6_67 : Upper (oddPrimorial 6) 67 29 :=
  upper_base 67 29 wheel_upper_67

theorem lower_6_3 : Lower (oddPrimorial 6) 3 0 :=
  lower_trivial _ _

theorem upper_7_67 : Upper (oddPrimorial 7) 67 29 :=
  upper_step 6 17 67 29 0
    (by decide) prime_6 upper_6_67 lower_6_3

theorem upper_8_67 : Upper (oddPrimorial 8) 67 29 :=
  upper_step 7 19 67 29 0
    (by decide) prime_7 upper_7_67 lower_7_3

theorem upper_9_67 : Upper (oddPrimorial 9) 67 29 :=
  upper_step 8 23 67 29 0
    (by decide) prime_8 upper_8_67 lower_8_2

theorem upper_10_67 : Upper (oddPrimorial 10) 67 29 :=
  upper_step 9 29 67 29 0
    (by decide) prime_9 upper_9_67 lower_9_2

theorem upper_11_67 : Upper (oddPrimorial 11) 67 29 :=
  upper_step 10 31 67 29 0
    (by decide) prime_10 upper_10_67 lower_10_2

theorem upper_12_67 : Upper (oddPrimorial 12) 67 29 :=
  upper_step 11 37 67 29 0
    (by decide) prime_11 upper_11_67 lower_11_1

theorem upper_13_67 : Upper (oddPrimorial 13) 67 29 :=
  upper_step 12 41 67 29 0
    (by decide) prime_12 upper_12_67 lower_12_1

theorem upper_14_67 : Upper (oddPrimorial 14) 67 29 :=
  upper_step 13 43 67 29 0
    (by decide) prime_13 upper_13_67 lower_13_1

theorem upper_15_67 : Upper (oddPrimorial 15) 67 29 :=
  upper_step 14 47 67 29 0
    (by decide) prime_14 upper_14_67 lower_14_1

theorem upper_16_67 : Upper (oddPrimorial 16) 67 29 :=
  upper_step 15 53 67 29 0
    (by decide) prime_15 upper_15_67 lower_15_1

theorem upper_17_67 : Upper (oddPrimorial 17) 67 29 :=
  upper_step 16 59 67 29 0
    (by decide) prime_16 upper_16_67 lower_16_1

theorem upper_18_67 : Upper (oddPrimorial 18) 67 29 :=
  upper_step 17 61 67 29 0
    (by decide) prime_17 upper_17_67 lower_17_1

theorem upper_19_67 : Upper (oddPrimorial 19) 67 29 :=
  upper_step 18 67 67 29 0
    (by decide) prime_18 upper_18_67 lower_18_1

theorem upper_124_67 : Upper (oddPrimorial 124) 67 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 124 by decide)) upper_19_67

theorem lower_125_45831 : Lower (oddPrimorial 125) 45831 3688 :=
  lower_step 124 691 45831 3717 29
    (by decide) prime_124 lower_124_45831 upper_124_67

theorem upper_6_66 : Upper (oddPrimorial 6) 66 29 :=
  upper_base 66 29 wheel_upper_66

theorem upper_7_66 : Upper (oddPrimorial 7) 66 29 :=
  upper_step 6 17 66 29 0
    (by decide) prime_6 upper_6_66 lower_6_3

theorem upper_8_66 : Upper (oddPrimorial 8) 66 29 :=
  upper_step 7 19 66 29 0
    (by decide) prime_7 upper_7_66 lower_7_3

theorem upper_9_66 : Upper (oddPrimorial 9) 66 29 :=
  upper_step 8 23 66 29 0
    (by decide) prime_8 upper_8_66 lower_8_2

theorem upper_10_66 : Upper (oddPrimorial 10) 66 29 :=
  upper_step 9 29 66 29 0
    (by decide) prime_9 upper_9_66 lower_9_2

theorem upper_11_66 : Upper (oddPrimorial 11) 66 29 :=
  upper_step 10 31 66 29 0
    (by decide) prime_10 upper_10_66 lower_10_2

theorem upper_12_66 : Upper (oddPrimorial 12) 66 29 :=
  upper_step 11 37 66 29 0
    (by decide) prime_11 upper_11_66 lower_11_1

theorem upper_13_66 : Upper (oddPrimorial 13) 66 29 :=
  upper_step 12 41 66 29 0
    (by decide) prime_12 upper_12_66 lower_12_1

theorem upper_14_66 : Upper (oddPrimorial 14) 66 29 :=
  upper_step 13 43 66 29 0
    (by decide) prime_13 upper_13_66 lower_13_1

theorem upper_15_66 : Upper (oddPrimorial 15) 66 29 :=
  upper_step 14 47 66 29 0
    (by decide) prime_14 upper_14_66 lower_14_1

theorem upper_16_66 : Upper (oddPrimorial 16) 66 29 :=
  upper_step 15 53 66 29 0
    (by decide) prime_15 upper_15_66 lower_15_1

theorem upper_17_66 : Upper (oddPrimorial 17) 66 29 :=
  upper_step 16 59 66 29 0
    (by decide) prime_16 upper_16_66 lower_16_1

theorem upper_18_66 : Upper (oddPrimorial 18) 66 29 :=
  upper_step 17 61 66 29 0
    (by decide) prime_17 upper_17_66 lower_17_1

theorem upper_125_66 : Upper (oddPrimorial 125) 66 29 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 125 by decide)) upper_18_66

theorem lower_126_45831 : Lower (oddPrimorial 126) 45831 3659 :=
  lower_step 125 701 45831 3688 29
    (by decide) prime_125 lower_125_45831 upper_125_66

theorem upper_6_65 : Upper (oddPrimorial 6) 65 28 :=
  upper_base 65 28 wheel_upper_65

theorem upper_7_65 : Upper (oddPrimorial 7) 65 28 :=
  upper_step 6 17 65 28 0
    (by decide) prime_6 upper_6_65 lower_6_3

theorem upper_8_65 : Upper (oddPrimorial 8) 65 28 :=
  upper_step 7 19 65 28 0
    (by decide) prime_7 upper_7_65 lower_7_3

theorem upper_9_65 : Upper (oddPrimorial 9) 65 28 :=
  upper_step 8 23 65 28 0
    (by decide) prime_8 upper_8_65 lower_8_2

theorem upper_10_65 : Upper (oddPrimorial 10) 65 28 :=
  upper_step 9 29 65 28 0
    (by decide) prime_9 upper_9_65 lower_9_2

theorem upper_11_65 : Upper (oddPrimorial 11) 65 28 :=
  upper_step 10 31 65 28 0
    (by decide) prime_10 upper_10_65 lower_10_2

theorem upper_12_65 : Upper (oddPrimorial 12) 65 28 :=
  upper_step 11 37 65 28 0
    (by decide) prime_11 upper_11_65 lower_11_1

theorem upper_13_65 : Upper (oddPrimorial 13) 65 28 :=
  upper_step 12 41 65 28 0
    (by decide) prime_12 upper_12_65 lower_12_1

theorem upper_14_65 : Upper (oddPrimorial 14) 65 28 :=
  upper_step 13 43 65 28 0
    (by decide) prime_13 upper_13_65 lower_13_1

theorem upper_15_65 : Upper (oddPrimorial 15) 65 28 :=
  upper_step 14 47 65 28 0
    (by decide) prime_14 upper_14_65 lower_14_1

theorem upper_16_65 : Upper (oddPrimorial 16) 65 28 :=
  upper_step 15 53 65 28 0
    (by decide) prime_15 upper_15_65 lower_15_1

theorem upper_17_65 : Upper (oddPrimorial 17) 65 28 :=
  upper_step 16 59 65 28 0
    (by decide) prime_16 upper_16_65 lower_16_1

theorem upper_18_65 : Upper (oddPrimorial 18) 65 28 :=
  upper_step 17 61 65 28 0
    (by decide) prime_17 upper_17_65 lower_17_1

theorem upper_126_65 : Upper (oddPrimorial 126) 65 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 126 by decide)) upper_18_65

theorem lower_127_45831 : Lower (oddPrimorial 127) 45831 3631 :=
  lower_step 126 709 45831 3659 28
    (by decide) prime_126 lower_126_45831 upper_126_65

theorem upper_6_64 : Upper (oddPrimorial 6) 64 28 :=
  upper_base 64 28 wheel_upper_64

theorem upper_7_64 : Upper (oddPrimorial 7) 64 28 :=
  upper_step 6 17 64 28 0
    (by decide) prime_6 upper_6_64 lower_6_3

theorem upper_8_64 : Upper (oddPrimorial 8) 64 28 :=
  upper_step 7 19 64 28 0
    (by decide) prime_7 upper_7_64 lower_7_3

theorem upper_9_64 : Upper (oddPrimorial 9) 64 28 :=
  upper_step 8 23 64 28 0
    (by decide) prime_8 upper_8_64 lower_8_2

theorem upper_10_64 : Upper (oddPrimorial 10) 64 28 :=
  upper_step 9 29 64 28 0
    (by decide) prime_9 upper_9_64 lower_9_2

theorem upper_11_64 : Upper (oddPrimorial 11) 64 28 :=
  upper_step 10 31 64 28 0
    (by decide) prime_10 upper_10_64 lower_10_2

theorem upper_12_64 : Upper (oddPrimorial 12) 64 28 :=
  upper_step 11 37 64 28 0
    (by decide) prime_11 upper_11_64 lower_11_1

theorem upper_13_64 : Upper (oddPrimorial 13) 64 28 :=
  upper_step 12 41 64 28 0
    (by decide) prime_12 upper_12_64 lower_12_1

theorem upper_14_64 : Upper (oddPrimorial 14) 64 28 :=
  upper_step 13 43 64 28 0
    (by decide) prime_13 upper_13_64 lower_13_1

theorem upper_15_64 : Upper (oddPrimorial 15) 64 28 :=
  upper_step 14 47 64 28 0
    (by decide) prime_14 upper_14_64 lower_14_1

theorem upper_16_64 : Upper (oddPrimorial 16) 64 28 :=
  upper_step 15 53 64 28 0
    (by decide) prime_15 upper_15_64 lower_15_1

theorem upper_17_64 : Upper (oddPrimorial 17) 64 28 :=
  upper_step 16 59 64 28 0
    (by decide) prime_16 upper_16_64 lower_16_1

theorem upper_18_64 : Upper (oddPrimorial 18) 64 28 :=
  upper_step 17 61 64 28 0
    (by decide) prime_17 upper_17_64 lower_17_1

theorem upper_127_64 : Upper (oddPrimorial 127) 64 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 127 by decide)) upper_18_64

theorem lower_128_45831 : Lower (oddPrimorial 128) 45831 3603 :=
  lower_step 127 719 45831 3631 28
    (by decide) prime_127 lower_127_45831 upper_127_64

theorem upper_128_64 : Upper (oddPrimorial 128) 64 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 128 by decide)) upper_18_64

theorem lower_129_45831 : Lower (oddPrimorial 129) 45831 3575 :=
  lower_step 128 727 45831 3603 28
    (by decide) prime_128 lower_128_45831 upper_128_64

theorem upper_6_63 : Upper (oddPrimorial 6) 63 28 :=
  upper_base 63 28 wheel_upper_63

theorem upper_7_63 : Upper (oddPrimorial 7) 63 28 :=
  upper_step 6 17 63 28 0
    (by decide) prime_6 upper_6_63 lower_6_3

theorem upper_8_63 : Upper (oddPrimorial 8) 63 28 :=
  upper_step 7 19 63 28 0
    (by decide) prime_7 upper_7_63 lower_7_3

theorem upper_9_63 : Upper (oddPrimorial 9) 63 28 :=
  upper_step 8 23 63 28 0
    (by decide) prime_8 upper_8_63 lower_8_2

theorem upper_10_63 : Upper (oddPrimorial 10) 63 28 :=
  upper_step 9 29 63 28 0
    (by decide) prime_9 upper_9_63 lower_9_2

theorem upper_11_63 : Upper (oddPrimorial 11) 63 28 :=
  upper_step 10 31 63 28 0
    (by decide) prime_10 upper_10_63 lower_10_2

theorem upper_12_63 : Upper (oddPrimorial 12) 63 28 :=
  upper_step 11 37 63 28 0
    (by decide) prime_11 upper_11_63 lower_11_1

theorem upper_13_63 : Upper (oddPrimorial 13) 63 28 :=
  upper_step 12 41 63 28 0
    (by decide) prime_12 upper_12_63 lower_12_1

theorem upper_14_63 : Upper (oddPrimorial 14) 63 28 :=
  upper_step 13 43 63 28 0
    (by decide) prime_13 upper_13_63 lower_13_1

theorem upper_15_63 : Upper (oddPrimorial 15) 63 28 :=
  upper_step 14 47 63 28 0
    (by decide) prime_14 upper_14_63 lower_14_1

theorem upper_16_63 : Upper (oddPrimorial 16) 63 28 :=
  upper_step 15 53 63 28 0
    (by decide) prime_15 upper_15_63 lower_15_1

theorem upper_17_63 : Upper (oddPrimorial 17) 63 28 :=
  upper_step 16 59 63 28 0
    (by decide) prime_16 upper_16_63 lower_16_1

theorem upper_18_63 : Upper (oddPrimorial 18) 63 28 :=
  upper_step 17 61 63 28 0
    (by decide) prime_17 upper_17_63 lower_17_1

theorem upper_129_63 : Upper (oddPrimorial 129) 63 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 129 by decide)) upper_18_63

theorem lower_130_45831 : Lower (oddPrimorial 130) 45831 3547 :=
  lower_step 129 733 45831 3575 28
    (by decide) prime_129 lower_129_45831 upper_129_63

theorem upper_130_63 : Upper (oddPrimorial 130) 63 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 130 by decide)) upper_18_63

theorem lower_131_45831 : Lower (oddPrimorial 131) 45831 3519 :=
  lower_step 130 739 45831 3547 28
    (by decide) prime_130 lower_130_45831 upper_130_63

theorem upper_6_62 : Upper (oddPrimorial 6) 62 28 :=
  upper_base 62 28 wheel_upper_62

theorem upper_7_62 : Upper (oddPrimorial 7) 62 28 :=
  upper_step 6 17 62 28 0
    (by decide) prime_6 upper_6_62 lower_6_3

theorem upper_8_62 : Upper (oddPrimorial 8) 62 28 :=
  upper_step 7 19 62 28 0
    (by decide) prime_7 upper_7_62 lower_7_3

theorem upper_9_62 : Upper (oddPrimorial 9) 62 28 :=
  upper_step 8 23 62 28 0
    (by decide) prime_8 upper_8_62 lower_8_2

theorem upper_10_62 : Upper (oddPrimorial 10) 62 28 :=
  upper_step 9 29 62 28 0
    (by decide) prime_9 upper_9_62 lower_9_2

theorem upper_11_62 : Upper (oddPrimorial 11) 62 28 :=
  upper_step 10 31 62 28 0
    (by decide) prime_10 upper_10_62 lower_10_2

theorem upper_12_62 : Upper (oddPrimorial 12) 62 28 :=
  upper_step 11 37 62 28 0
    (by decide) prime_11 upper_11_62 lower_11_1

theorem upper_13_62 : Upper (oddPrimorial 13) 62 28 :=
  upper_step 12 41 62 28 0
    (by decide) prime_12 upper_12_62 lower_12_1

theorem upper_14_62 : Upper (oddPrimorial 14) 62 28 :=
  upper_step 13 43 62 28 0
    (by decide) prime_13 upper_13_62 lower_13_1

theorem upper_15_62 : Upper (oddPrimorial 15) 62 28 :=
  upper_step 14 47 62 28 0
    (by decide) prime_14 upper_14_62 lower_14_1

theorem upper_16_62 : Upper (oddPrimorial 16) 62 28 :=
  upper_step 15 53 62 28 0
    (by decide) prime_15 upper_15_62 lower_15_1

theorem upper_17_62 : Upper (oddPrimorial 17) 62 28 :=
  upper_step 16 59 62 28 0
    (by decide) prime_16 upper_16_62 lower_16_1

theorem upper_18_62 : Upper (oddPrimorial 18) 62 28 :=
  upper_step 17 61 62 28 0
    (by decide) prime_17 upper_17_62 lower_17_1

theorem upper_131_62 : Upper (oddPrimorial 131) 62 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 131 by decide)) upper_18_62

theorem lower_132_45831 : Lower (oddPrimorial 132) 45831 3491 :=
  lower_step 131 743 45831 3519 28
    (by decide) prime_131 lower_131_45831 upper_131_62

theorem upper_132_62 : Upper (oddPrimorial 132) 62 28 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 132 by decide)) upper_18_62

theorem lower_133_45831 : Lower (oddPrimorial 133) 45831 3463 :=
  lower_step 132 751 45831 3491 28
    (by decide) prime_132 lower_132_45831 upper_132_62

theorem upper_6_61 : Upper (oddPrimorial 6) 61 27 :=
  upper_base 61 27 wheel_upper_61

theorem upper_7_61 : Upper (oddPrimorial 7) 61 27 :=
  upper_step 6 17 61 27 0
    (by decide) prime_6 upper_6_61 lower_6_3

theorem upper_8_61 : Upper (oddPrimorial 8) 61 27 :=
  upper_step 7 19 61 27 0
    (by decide) prime_7 upper_7_61 lower_7_3

theorem upper_9_61 : Upper (oddPrimorial 9) 61 27 :=
  upper_step 8 23 61 27 0
    (by decide) prime_8 upper_8_61 lower_8_2

theorem upper_10_61 : Upper (oddPrimorial 10) 61 27 :=
  upper_step 9 29 61 27 0
    (by decide) prime_9 upper_9_61 lower_9_2

theorem lower_10_1 : Lower (oddPrimorial 10) 1 0 :=
  lower_trivial _ _

theorem upper_11_61 : Upper (oddPrimorial 11) 61 27 :=
  upper_step 10 31 61 27 0
    (by decide) prime_10 upper_10_61 lower_10_1

theorem upper_12_61 : Upper (oddPrimorial 12) 61 27 :=
  upper_step 11 37 61 27 0
    (by decide) prime_11 upper_11_61 lower_11_1

theorem upper_13_61 : Upper (oddPrimorial 13) 61 27 :=
  upper_step 12 41 61 27 0
    (by decide) prime_12 upper_12_61 lower_12_1

theorem upper_14_61 : Upper (oddPrimorial 14) 61 27 :=
  upper_step 13 43 61 27 0
    (by decide) prime_13 upper_13_61 lower_13_1

theorem upper_15_61 : Upper (oddPrimorial 15) 61 27 :=
  upper_step 14 47 61 27 0
    (by decide) prime_14 upper_14_61 lower_14_1

theorem upper_16_61 : Upper (oddPrimorial 16) 61 27 :=
  upper_step 15 53 61 27 0
    (by decide) prime_15 upper_15_61 lower_15_1

theorem upper_17_61 : Upper (oddPrimorial 17) 61 27 :=
  upper_step 16 59 61 27 0
    (by decide) prime_16 upper_16_61 lower_16_1

theorem upper_18_61 : Upper (oddPrimorial 18) 61 27 :=
  upper_step 17 61 61 27 0
    (by decide) prime_17 upper_17_61 lower_17_1

theorem upper_133_61 : Upper (oddPrimorial 133) 61 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 133 by decide)) upper_18_61

theorem lower_134_45831 : Lower (oddPrimorial 134) 45831 3436 :=
  lower_step 133 757 45831 3463 27
    (by decide) prime_133 lower_133_45831 upper_133_61

theorem upper_134_61 : Upper (oddPrimorial 134) 61 27 :=
  upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 134 by decide)) upper_18_61

theorem lower_135_45831 : Lower (oddPrimorial 135) 45831 3409 :=
  lower_step 134 761 45831 3436 27
    (by decide) prime_134 lower_134_45831 upper_134_61

theorem upper_6_60 : Upper (oddPrimorial 6) 60 26 :=
  upper_base 60 26 wheel_upper_60

theorem upper_7_60 : Upper (oddPrimorial 7) 60 26 :=
  upper_step 6 17 60 26 0
    (by decide) prime_6 upper_6_60 lower_6_3

theorem upper_8_60 : Upper (oddPrimorial 8) 60 26 :=
  upper_step 7 19 60 26 0
    (by decide) prime_7 upper_7_60 lower_7_3

theorem upper_9_60 : Upper (oddPrimorial 9) 60 26 :=
  upper_step 8 23 60 26 0
    (by decide) prime_8 upper_8_60 lower_8_2

theorem upper_10_60 : Upper (oddPrimorial 10) 60 26 :=
  upper_step 9 29 60 26 0
    (by decide) prime_9 upper_9_60 lower_9_2

theorem upper_11_60 : Upper (oddPrimorial 11) 60 26 :=
  upper_step 10 31 60 26 0
    (by decide) prime_10 upper_10_60 lower_10_1

theorem upper_12_60 : Upper (oddPrimorial 12) 60 26 :=
  upper_step 11 37 60 26 0
    (by decide) prime_11 upper_11_60 lower_11_1

theorem upper_13_60 : Upper (oddPrimorial 13) 60 26 :=
  upper_step 12 41 60 26 0
    (by decide) prime_12 upper_12_60 lower_12_1

theorem upper_14_60 : Upper (oddPrimorial 14) 60 26 :=
  upper_step 13 43 60 26 0
    (by decide) prime_13 upper_13_60 lower_13_1

theorem upper_15_60 : Upper (oddPrimorial 15) 60 26 :=
  upper_step 14 47 60 26 0
    (by decide) prime_14 upper_14_60 lower_14_1

theorem upper_16_60 : Upper (oddPrimorial 16) 60 26 :=
  upper_step 15 53 60 26 0
    (by decide) prime_15 upper_15_60 lower_15_1

theorem upper_17_60 : Upper (oddPrimorial 17) 60 26 :=
  upper_step 16 59 60 26 0
    (by decide) prime_16 upper_16_60 lower_16_1

theorem upper_135_60 : Upper (oddPrimorial 135) 60 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 135 by decide)) upper_17_60

theorem lower_136_45831 : Lower (oddPrimorial 136) 45831 3383 :=
  lower_step 135 769 45831 3409 26
    (by decide) prime_135 lower_135_45831 upper_135_60

theorem upper_136_60 : Upper (oddPrimorial 136) 60 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 136 by decide)) upper_17_60

theorem lower_137_45831 : Lower (oddPrimorial 137) 45831 3357 :=
  lower_step 136 773 45831 3383 26
    (by decide) prime_136 lower_136_45831 upper_136_60

theorem upper_6_59 : Upper (oddPrimorial 6) 59 26 :=
  upper_base 59 26 wheel_upper_59

theorem upper_7_59 : Upper (oddPrimorial 7) 59 26 :=
  upper_step 6 17 59 26 0
    (by decide) prime_6 upper_6_59 lower_6_3

theorem upper_8_59 : Upper (oddPrimorial 8) 59 26 :=
  upper_step 7 19 59 26 0
    (by decide) prime_7 upper_7_59 lower_7_3

theorem upper_9_59 : Upper (oddPrimorial 9) 59 26 :=
  upper_step 8 23 59 26 0
    (by decide) prime_8 upper_8_59 lower_8_2

theorem upper_10_59 : Upper (oddPrimorial 10) 59 26 :=
  upper_step 9 29 59 26 0
    (by decide) prime_9 upper_9_59 lower_9_2

theorem upper_11_59 : Upper (oddPrimorial 11) 59 26 :=
  upper_step 10 31 59 26 0
    (by decide) prime_10 upper_10_59 lower_10_1

theorem upper_12_59 : Upper (oddPrimorial 12) 59 26 :=
  upper_step 11 37 59 26 0
    (by decide) prime_11 upper_11_59 lower_11_1

theorem upper_13_59 : Upper (oddPrimorial 13) 59 26 :=
  upper_step 12 41 59 26 0
    (by decide) prime_12 upper_12_59 lower_12_1

theorem upper_14_59 : Upper (oddPrimorial 14) 59 26 :=
  upper_step 13 43 59 26 0
    (by decide) prime_13 upper_13_59 lower_13_1

theorem upper_15_59 : Upper (oddPrimorial 15) 59 26 :=
  upper_step 14 47 59 26 0
    (by decide) prime_14 upper_14_59 lower_14_1

theorem upper_16_59 : Upper (oddPrimorial 16) 59 26 :=
  upper_step 15 53 59 26 0
    (by decide) prime_15 upper_15_59 lower_15_1

theorem upper_17_59 : Upper (oddPrimorial 17) 59 26 :=
  upper_step 16 59 59 26 0
    (by decide) prime_16 upper_16_59 lower_16_1

theorem upper_137_59 : Upper (oddPrimorial 137) 59 26 :=
  upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 137 by decide)) upper_17_59

theorem lower_138_45831 : Lower (oddPrimorial 138) 45831 3331 :=
  lower_step 137 787 45831 3357 26
    (by decide) prime_137 lower_137_45831 upper_137_59

theorem upper_6_58 : Upper (oddPrimorial 6) 58 26 :=
  upper_base 58 26 wheel_upper_58

theorem upper_7_58 : Upper (oddPrimorial 7) 58 26 :=
  upper_step 6 17 58 26 0
    (by decide) prime_6 upper_6_58 lower_6_3

theorem upper_8_58 : Upper (oddPrimorial 8) 58 26 :=
  upper_step 7 19 58 26 0
    (by decide) prime_7 upper_7_58 lower_7_3

theorem upper_9_58 : Upper (oddPrimorial 9) 58 26 :=
  upper_step 8 23 58 26 0
    (by decide) prime_8 upper_8_58 lower_8_2

theorem upper_10_58 : Upper (oddPrimorial 10) 58 26 :=
  upper_step 9 29 58 26 0
    (by decide) prime_9 upper_9_58 lower_9_2

end JacobsthalH335
