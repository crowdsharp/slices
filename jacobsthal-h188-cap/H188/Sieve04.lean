import H188.Sieve03


namespace JacobsthalH188
open JacobsthalFormal

theorem upper_8_31 : Upper (oddPrimorial 8) 31 16 :=
  upper_step 7 19 31 16 0
    (by decide) prime_7 upper_7_31 lower_7_1

theorem upper_9_31 : Upper (oddPrimorial 9) 31 16 :=
  upper_step 8 23 31 16 0
    (by decide) prime_8 upper_8_31 lower_8_1

theorem upper_10_31 : Upper (oddPrimorial 10) 31 16 :=
  upper_step 9 29 31 16 0
    (by decide) prime_9 upper_9_31 lower_9_1

theorem upper_11_31 : Upper (oddPrimorial 11) 31 16 :=
  upper_step 10 31 31 16 0
    (by decide) prime_10 upper_10_31 lower_10_1

theorem upper_79_31 : Upper (oddPrimorial 79) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 79 by decide)) upper_11_31

theorem lower_80_12492 : Lower (oddPrimorial 80) 12492 1076 :=
  lower_step 79 409 12492 1092 16
    (by decide) prime_79 lower_79_12492 upper_79_31

theorem upper_6_30 : Upper (oddPrimorial 6) 30 15 :=
  upper_base 30 15 wheel_upper_30

theorem upper_7_30 : Upper (oddPrimorial 7) 30 15 :=
  upper_step 6 17 30 15 0
    (by decide) prime_6 upper_6_30 lower_6_1

theorem upper_8_30 : Upper (oddPrimorial 8) 30 15 :=
  upper_step 7 19 30 15 0
    (by decide) prime_7 upper_7_30 lower_7_1

theorem upper_9_30 : Upper (oddPrimorial 9) 30 15 :=
  upper_step 8 23 30 15 0
    (by decide) prime_8 upper_8_30 lower_8_1

theorem upper_10_30 : Upper (oddPrimorial 10) 30 15 :=
  upper_step 9 29 30 15 0
    (by decide) prime_9 upper_9_30 lower_9_1

theorem upper_80_30 : Upper (oddPrimorial 80) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 80 by decide)) upper_10_30

theorem lower_81_12492 : Lower (oddPrimorial 81) 12492 1061 :=
  lower_step 80 419 12492 1076 15
    (by decide) prime_80 lower_80_12492 upper_80_30

theorem upper_81_30 : Upper (oddPrimorial 81) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 81 by decide)) upper_10_30

theorem lower_82_12492 : Lower (oddPrimorial 82) 12492 1046 :=
  lower_step 81 421 12492 1061 15
    (by decide) prime_81 lower_81_12492 upper_81_30

theorem upper_6_29 : Upper (oddPrimorial 6) 29 15 :=
  upper_base 29 15 wheel_upper_29

theorem upper_7_29 : Upper (oddPrimorial 7) 29 15 :=
  upper_step 6 17 29 15 0
    (by decide) prime_6 upper_6_29 lower_6_1

theorem upper_8_29 : Upper (oddPrimorial 8) 29 15 :=
  upper_step 7 19 29 15 0
    (by decide) prime_7 upper_7_29 lower_7_1

theorem upper_9_29 : Upper (oddPrimorial 9) 29 15 :=
  upper_step 8 23 29 15 0
    (by decide) prime_8 upper_8_29 lower_8_1

theorem upper_10_29 : Upper (oddPrimorial 10) 29 15 :=
  upper_step 9 29 29 15 0
    (by decide) prime_9 upper_9_29 lower_9_1

theorem upper_82_29 : Upper (oddPrimorial 82) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 82 by decide)) upper_10_29

theorem lower_83_12492 : Lower (oddPrimorial 83) 12492 1031 :=
  lower_step 82 431 12492 1046 15
    (by decide) prime_82 lower_82_12492 upper_82_29

theorem upper_83_29 : Upper (oddPrimorial 83) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 83 by decide)) upper_10_29

theorem lower_84_12492 : Lower (oddPrimorial 84) 12492 1016 :=
  lower_step 83 433 12492 1031 15
    (by decide) prime_83 lower_83_12492 upper_83_29

theorem upper_84_29 : Upper (oddPrimorial 84) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 84 by decide)) upper_10_29

theorem lower_85_12492 : Lower (oddPrimorial 85) 12492 1001 :=
  lower_step 84 439 12492 1016 15
    (by decide) prime_84 lower_84_12492 upper_84_29

theorem upper_85_29 : Upper (oddPrimorial 85) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (show 10 ≤ 85 by decide)) upper_10_29

theorem lower_86_12492 : Lower (oddPrimorial 86) 12492 986 :=
  lower_step 85 443 12492 1001 15
    (by decide) prime_85 lower_85_12492 upper_85_29

theorem upper_6_28 : Upper (oddPrimorial 6) 28 14 :=
  upper_base 28 14 wheel_upper_28

theorem upper_7_28 : Upper (oddPrimorial 7) 28 14 :=
  upper_step 6 17 28 14 0
    (by decide) prime_6 upper_6_28 lower_6_1

theorem upper_8_28 : Upper (oddPrimorial 8) 28 14 :=
  upper_step 7 19 28 14 0
    (by decide) prime_7 upper_7_28 lower_7_1

theorem upper_9_28 : Upper (oddPrimorial 9) 28 14 :=
  upper_step 8 23 28 14 0
    (by decide) prime_8 upper_8_28 lower_8_1

theorem upper_86_28 : Upper (oddPrimorial 86) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 86 by decide)) upper_9_28

theorem lower_87_12492 : Lower (oddPrimorial 87) 12492 972 :=
  lower_step 86 449 12492 986 14
    (by decide) prime_86 lower_86_12492 upper_86_28

theorem upper_87_28 : Upper (oddPrimorial 87) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 87 by decide)) upper_9_28

theorem lower_88_12492 : Lower (oddPrimorial 88) 12492 958 :=
  lower_step 87 457 12492 972 14
    (by decide) prime_87 lower_87_12492 upper_87_28

theorem upper_88_28 : Upper (oddPrimorial 88) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 88 by decide)) upper_9_28

theorem lower_89_12492 : Lower (oddPrimorial 89) 12492 944 :=
  lower_step 88 461 12492 958 14
    (by decide) prime_88 lower_88_12492 upper_88_28

theorem upper_6_27 : Upper (oddPrimorial 6) 27 14 :=
  upper_base 27 14 wheel_upper_27

theorem upper_7_27 : Upper (oddPrimorial 7) 27 14 :=
  upper_step 6 17 27 14 0
    (by decide) prime_6 upper_6_27 lower_6_1

theorem upper_8_27 : Upper (oddPrimorial 8) 27 14 :=
  upper_step 7 19 27 14 0
    (by decide) prime_7 upper_7_27 lower_7_1

theorem upper_9_27 : Upper (oddPrimorial 9) 27 14 :=
  upper_step 8 23 27 14 0
    (by decide) prime_8 upper_8_27 lower_8_1

theorem upper_89_27 : Upper (oddPrimorial 89) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 89 by decide)) upper_9_27

theorem lower_90_12492 : Lower (oddPrimorial 90) 12492 930 :=
  lower_step 89 463 12492 944 14
    (by decide) prime_89 lower_89_12492 upper_89_27

theorem upper_90_27 : Upper (oddPrimorial 90) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 90 by decide)) upper_9_27

theorem lower_91_12492 : Lower (oddPrimorial 91) 12492 916 :=
  lower_step 90 467 12492 930 14
    (by decide) prime_90 lower_90_12492 upper_90_27

theorem upper_91_27 : Upper (oddPrimorial 91) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 91 by decide)) upper_9_27

theorem lower_92_12492 : Lower (oddPrimorial 92) 12492 902 :=
  lower_step 91 479 12492 916 14
    (by decide) prime_91 lower_91_12492 upper_91_27

theorem upper_6_26 : Upper (oddPrimorial 6) 26 14 :=
  upper_base 26 14 wheel_upper_26

theorem upper_7_26 : Upper (oddPrimorial 7) 26 14 :=
  upper_step 6 17 26 14 0
    (by decide) prime_6 upper_6_26 lower_6_1

theorem upper_8_26 : Upper (oddPrimorial 8) 26 14 :=
  upper_step 7 19 26 14 0
    (by decide) prime_7 upper_7_26 lower_7_1

theorem upper_9_26 : Upper (oddPrimorial 9) 26 14 :=
  upper_step 8 23 26 14 0
    (by decide) prime_8 upper_8_26 lower_8_1

theorem upper_92_26 : Upper (oddPrimorial 92) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 92 by decide)) upper_9_26

theorem lower_93_12492 : Lower (oddPrimorial 93) 12492 888 :=
  lower_step 92 487 12492 902 14
    (by decide) prime_92 lower_92_12492 upper_92_26

theorem upper_93_26 : Upper (oddPrimorial 93) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 93 by decide)) upper_9_26

theorem lower_94_12492 : Lower (oddPrimorial 94) 12492 874 :=
  lower_step 93 491 12492 888 14
    (by decide) prime_93 lower_93_12492 upper_93_26

theorem upper_94_26 : Upper (oddPrimorial 94) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 94 by decide)) upper_9_26

theorem lower_95_12492 : Lower (oddPrimorial 95) 12492 860 :=
  lower_step 94 499 12492 874 14
    (by decide) prime_94 lower_94_12492 upper_94_26

theorem upper_6_25 : Upper (oddPrimorial 6) 25 13 :=
  upper_base 25 13 wheel_upper_25

theorem upper_7_25 : Upper (oddPrimorial 7) 25 13 :=
  upper_step 6 17 25 13 0
    (by decide) prime_6 upper_6_25 lower_6_1

theorem upper_8_25 : Upper (oddPrimorial 8) 25 13 :=
  upper_step 7 19 25 13 0
    (by decide) prime_7 upper_7_25 lower_7_1

theorem upper_9_25 : Upper (oddPrimorial 9) 25 13 :=
  upper_step 8 23 25 13 0
    (by decide) prime_8 upper_8_25 lower_8_1

theorem upper_95_25 : Upper (oddPrimorial 95) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 95 by decide)) upper_9_25

theorem lower_96_12492 : Lower (oddPrimorial 96) 12492 847 :=
  lower_step 95 503 12492 860 13
    (by decide) prime_95 lower_95_12492 upper_95_25

theorem upper_96_25 : Upper (oddPrimorial 96) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 96 by decide)) upper_9_25

theorem lower_97_12492 : Lower (oddPrimorial 97) 12492 834 :=
  lower_step 96 509 12492 847 13
    (by decide) prime_96 lower_96_12492 upper_96_25

theorem upper_6_24 : Upper (oddPrimorial 6) 24 12 :=
  upper_base 24 12 wheel_upper_24

theorem upper_7_24 : Upper (oddPrimorial 7) 24 12 :=
  upper_step 6 17 24 12 0
    (by decide) prime_6 upper_6_24 lower_6_1

theorem upper_8_24 : Upper (oddPrimorial 8) 24 12 :=
  upper_step 7 19 24 12 0
    (by decide) prime_7 upper_7_24 lower_7_1

theorem upper_9_24 : Upper (oddPrimorial 9) 24 12 :=
  upper_step 8 23 24 12 0
    (by decide) prime_8 upper_8_24 lower_8_1

theorem upper_97_24 : Upper (oddPrimorial 97) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 97 by decide)) upper_9_24

theorem lower_98_12492 : Lower (oddPrimorial 98) 12492 822 :=
  lower_step 97 521 12492 834 12
    (by decide) prime_97 lower_97_12492 upper_97_24

theorem upper_98_24 : Upper (oddPrimorial 98) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 98 by decide)) upper_9_24

theorem lower_99_12492 : Lower (oddPrimorial 99) 12492 810 :=
  lower_step 98 523 12492 822 12
    (by decide) prime_98 lower_98_12492 upper_98_24

theorem upper_99_24 : Upper (oddPrimorial 99) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 99 by decide)) upper_9_24

theorem lower_100_12492 : Lower (oddPrimorial 100) 12492 798 :=
  lower_step 99 541 12492 810 12
    (by decide) prime_99 lower_99_12492 upper_99_24

theorem upper_6_23 : Upper (oddPrimorial 6) 23 12 :=
  upper_base 23 12 wheel_upper_23

theorem upper_7_23 : Upper (oddPrimorial 7) 23 12 :=
  upper_step 6 17 23 12 0
    (by decide) prime_6 upper_6_23 lower_6_1

theorem upper_8_23 : Upper (oddPrimorial 8) 23 12 :=
  upper_step 7 19 23 12 0
    (by decide) prime_7 upper_7_23 lower_7_1

theorem upper_9_23 : Upper (oddPrimorial 9) 23 12 :=
  upper_step 8 23 23 12 0
    (by decide) prime_8 upper_8_23 lower_8_1

theorem upper_100_23 : Upper (oddPrimorial 100) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 100 by decide)) upper_9_23

theorem lower_101_12492 : Lower (oddPrimorial 101) 12492 786 :=
  lower_step 100 547 12492 798 12
    (by decide) prime_100 lower_100_12492 upper_100_23

theorem upper_101_23 : Upper (oddPrimorial 101) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 101 by decide)) upper_9_23

theorem lower_102_12492 : Lower (oddPrimorial 102) 12492 774 :=
  lower_step 101 557 12492 786 12
    (by decide) prime_101 lower_101_12492 upper_101_23

theorem upper_102_23 : Upper (oddPrimorial 102) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 9 ≤ 102 by decide)) upper_9_23

theorem lower_103_12492 : Lower (oddPrimorial 103) 12492 762 :=
  lower_step 102 563 12492 774 12
    (by decide) prime_102 lower_102_12492 upper_102_23

theorem upper_6_22 : Upper (oddPrimorial 6) 22 12 :=
  upper_base 22 12 wheel_upper_22

theorem upper_7_22 : Upper (oddPrimorial 7) 22 12 :=
  upper_step 6 17 22 12 0
    (by decide) prime_6 upper_6_22 lower_6_1

theorem upper_8_22 : Upper (oddPrimorial 8) 22 12 :=
  upper_step 7 19 22 12 0
    (by decide) prime_7 upper_7_22 lower_7_1

theorem upper_103_22 : Upper (oddPrimorial 103) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 103 by decide)) upper_8_22

theorem lower_104_12492 : Lower (oddPrimorial 104) 12492 750 :=
  lower_step 103 569 12492 762 12
    (by decide) prime_103 lower_103_12492 upper_103_22

theorem upper_104_22 : Upper (oddPrimorial 104) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 104 by decide)) upper_8_22

theorem lower_105_12492 : Lower (oddPrimorial 105) 12492 738 :=
  lower_step 104 571 12492 750 12
    (by decide) prime_104 lower_104_12492 upper_104_22

theorem upper_105_22 : Upper (oddPrimorial 105) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 105 by decide)) upper_8_22

theorem lower_106_12492 : Lower (oddPrimorial 106) 12492 726 :=
  lower_step 105 577 12492 738 12
    (by decide) prime_105 lower_105_12492 upper_105_22

theorem upper_106_22 : Upper (oddPrimorial 106) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 106 by decide)) upper_8_22

theorem lower_107_12492 : Lower (oddPrimorial 107) 12492 714 :=
  lower_step 106 587 12492 726 12
    (by decide) prime_106 lower_106_12492 upper_106_22

theorem upper_107_22 : Upper (oddPrimorial 107) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 107 by decide)) upper_8_22

theorem lower_108_12492 : Lower (oddPrimorial 108) 12492 702 :=
  lower_step 107 593 12492 714 12
    (by decide) prime_107 lower_107_12492 upper_107_22

theorem upper_6_21 : Upper (oddPrimorial 6) 21 11 :=
  upper_base 21 11 wheel_upper_21

theorem upper_7_21 : Upper (oddPrimorial 7) 21 11 :=
  upper_step 6 17 21 11 0
    (by decide) prime_6 upper_6_21 lower_6_1

theorem upper_8_21 : Upper (oddPrimorial 8) 21 11 :=
  upper_step 7 19 21 11 0
    (by decide) prime_7 upper_7_21 lower_7_1

theorem upper_108_21 : Upper (oddPrimorial 108) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 108 by decide)) upper_8_21

theorem lower_109_12492 : Lower (oddPrimorial 109) 12492 691 :=
  lower_step 108 599 12492 702 11
    (by decide) prime_108 lower_108_12492 upper_108_21

theorem upper_109_21 : Upper (oddPrimorial 109) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 109 by decide)) upper_8_21

theorem lower_110_12492 : Lower (oddPrimorial 110) 12492 680 :=
  lower_step 109 601 12492 691 11
    (by decide) prime_109 lower_109_12492 upper_109_21

theorem upper_110_21 : Upper (oddPrimorial 110) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 110 by decide)) upper_8_21

theorem lower_111_12492 : Lower (oddPrimorial 111) 12492 669 :=
  lower_step 110 607 12492 680 11
    (by decide) prime_110 lower_110_12492 upper_110_21

theorem upper_111_21 : Upper (oddPrimorial 111) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 111 by decide)) upper_8_21

theorem lower_112_12492 : Lower (oddPrimorial 112) 12492 658 :=
  lower_step 111 613 12492 669 11
    (by decide) prime_111 lower_111_12492 upper_111_21

theorem upper_112_21 : Upper (oddPrimorial 112) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 112 by decide)) upper_8_21

theorem lower_113_12492 : Lower (oddPrimorial 113) 12492 647 :=
  lower_step 112 617 12492 658 11
    (by decide) prime_112 lower_112_12492 upper_112_21

theorem upper_113_21 : Upper (oddPrimorial 113) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 113 by decide)) upper_8_21

theorem lower_114_12492 : Lower (oddPrimorial 114) 12492 636 :=
  lower_step 113 619 12492 647 11
    (by decide) prime_113 lower_113_12492 upper_113_21

theorem upper_6_20 : Upper (oddPrimorial 6) 20 11 :=
  upper_base 20 11 wheel_upper_20

theorem upper_7_20 : Upper (oddPrimorial 7) 20 11 :=
  upper_step 6 17 20 11 0
    (by decide) prime_6 upper_6_20 lower_6_1

theorem upper_8_20 : Upper (oddPrimorial 8) 20 11 :=
  upper_step 7 19 20 11 0
    (by decide) prime_7 upper_7_20 lower_7_1

theorem upper_114_20 : Upper (oddPrimorial 114) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 114 by decide)) upper_8_20

theorem lower_115_12492 : Lower (oddPrimorial 115) 12492 625 :=
  lower_step 114 631 12492 636 11
    (by decide) prime_114 lower_114_12492 upper_114_20

theorem upper_115_20 : Upper (oddPrimorial 115) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 115 by decide)) upper_8_20

theorem lower_116_12492 : Lower (oddPrimorial 116) 12492 614 :=
  lower_step 115 641 12492 625 11
    (by decide) prime_115 lower_115_12492 upper_115_20

theorem upper_116_20 : Upper (oddPrimorial 116) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 116 by decide)) upper_8_20

theorem lower_117_12492 : Lower (oddPrimorial 117) 12492 603 :=
  lower_step 116 643 12492 614 11
    (by decide) prime_116 lower_116_12492 upper_116_20

theorem upper_117_20 : Upper (oddPrimorial 117) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 117 by decide)) upper_8_20

theorem lower_118_12492 : Lower (oddPrimorial 118) 12492 592 :=
  lower_step 117 647 12492 603 11
    (by decide) prime_117 lower_117_12492 upper_117_20

theorem upper_118_20 : Upper (oddPrimorial 118) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 118 by decide)) upper_8_20

theorem lower_119_12492 : Lower (oddPrimorial 119) 12492 581 :=
  lower_step 118 653 12492 592 11
    (by decide) prime_118 lower_118_12492 upper_118_20

theorem upper_6_19 : Upper (oddPrimorial 6) 19 11 :=
  upper_base 19 11 wheel_upper_19

theorem upper_7_19 : Upper (oddPrimorial 7) 19 11 :=
  upper_step 6 17 19 11 0
    (by decide) prime_6 upper_6_19 lower_6_1

theorem upper_8_19 : Upper (oddPrimorial 8) 19 11 :=
  upper_step 7 19 19 11 0
    (by decide) prime_7 upper_7_19 lower_7_1

theorem upper_119_19 : Upper (oddPrimorial 119) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 119 by decide)) upper_8_19

theorem lower_120_12492 : Lower (oddPrimorial 120) 12492 570 :=
  lower_step 119 659 12492 581 11
    (by decide) prime_119 lower_119_12492 upper_119_19

theorem upper_120_19 : Upper (oddPrimorial 120) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 120 by decide)) upper_8_19

theorem lower_121_12492 : Lower (oddPrimorial 121) 12492 559 :=
  lower_step 120 661 12492 570 11
    (by decide) prime_120 lower_120_12492 upper_120_19

theorem upper_121_19 : Upper (oddPrimorial 121) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 121 by decide)) upper_8_19

theorem lower_122_12492 : Lower (oddPrimorial 122) 12492 548 :=
  lower_step 121 673 12492 559 11
    (by decide) prime_121 lower_121_12492 upper_121_19

theorem upper_122_19 : Upper (oddPrimorial 122) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 122 by decide)) upper_8_19

theorem lower_123_12492 : Lower (oddPrimorial 123) 12492 537 :=
  lower_step 122 677 12492 548 11
    (by decide) prime_122 lower_122_12492 upper_122_19

theorem upper_123_19 : Upper (oddPrimorial 123) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 123 by decide)) upper_8_19

theorem lower_124_12492 : Lower (oddPrimorial 124) 12492 526 :=
  lower_step 123 683 12492 537 11
    (by decide) prime_123 lower_123_12492 upper_123_19

theorem upper_124_19 : Upper (oddPrimorial 124) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (show 8 ≤ 124 by decide)) upper_8_19

theorem lower_125_12492 : Lower (oddPrimorial 125) 12492 515 :=
  lower_step 124 691 12492 526 11
    (by decide) prime_124 lower_124_12492 upper_124_19

theorem upper_6_18 : Upper (oddPrimorial 6) 18 10 :=
  upper_base 18 10 wheel_upper_18

theorem upper_7_18 : Upper (oddPrimorial 7) 18 10 :=
  upper_step 6 17 18 10 0
    (by decide) prime_6 upper_6_18 lower_6_1

theorem upper_125_18 : Upper (oddPrimorial 125) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 125 by decide)) upper_7_18

theorem lower_126_12492 : Lower (oddPrimorial 126) 12492 505 :=
  lower_step 125 701 12492 515 10
    (by decide) prime_125 lower_125_12492 upper_125_18

theorem upper_126_18 : Upper (oddPrimorial 126) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 126 by decide)) upper_7_18

theorem lower_127_12492 : Lower (oddPrimorial 127) 12492 495 :=
  lower_step 126 709 12492 505 10
    (by decide) prime_126 lower_126_12492 upper_126_18

theorem upper_127_18 : Upper (oddPrimorial 127) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 127 by decide)) upper_7_18

theorem lower_128_12492 : Lower (oddPrimorial 128) 12492 485 :=
  lower_step 127 719 12492 495 10
    (by decide) prime_127 lower_127_12492 upper_127_18

theorem upper_128_18 : Upper (oddPrimorial 128) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 128 by decide)) upper_7_18

theorem lower_129_12492 : Lower (oddPrimorial 129) 12492 475 :=
  lower_step 128 727 12492 485 10
    (by decide) prime_128 lower_128_12492 upper_128_18

theorem upper_129_18 : Upper (oddPrimorial 129) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 129 by decide)) upper_7_18

theorem lower_130_12492 : Lower (oddPrimorial 130) 12492 465 :=
  lower_step 129 733 12492 475 10
    (by decide) prime_129 lower_129_12492 upper_129_18

theorem upper_6_17 : Upper (oddPrimorial 6) 17 10 :=
  upper_base 17 10 wheel_upper_17

theorem upper_7_17 : Upper (oddPrimorial 7) 17 10 :=
  upper_step 6 17 17 10 0
    (by decide) prime_6 upper_6_17 lower_6_1

theorem upper_130_17 : Upper (oddPrimorial 130) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 130 by decide)) upper_7_17

theorem lower_131_12492 : Lower (oddPrimorial 131) 12492 455 :=
  lower_step 130 739 12492 465 10
    (by decide) prime_130 lower_130_12492 upper_130_17

theorem upper_131_17 : Upper (oddPrimorial 131) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 131 by decide)) upper_7_17

theorem lower_132_12492 : Lower (oddPrimorial 132) 12492 445 :=
  lower_step 131 743 12492 455 10
    (by decide) prime_131 lower_131_12492 upper_131_17

theorem upper_132_17 : Upper (oddPrimorial 132) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 132 by decide)) upper_7_17

theorem lower_133_12492 : Lower (oddPrimorial 133) 12492 435 :=
  lower_step 132 751 12492 445 10
    (by decide) prime_132 lower_132_12492 upper_132_17

theorem upper_133_17 : Upper (oddPrimorial 133) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 133 by decide)) upper_7_17

theorem lower_134_12492 : Lower (oddPrimorial 134) 12492 425 :=
  lower_step 133 757 12492 435 10
    (by decide) prime_133 lower_133_12492 upper_133_17

theorem upper_134_17 : Upper (oddPrimorial 134) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 134 by decide)) upper_7_17

theorem lower_135_12492 : Lower (oddPrimorial 135) 12492 415 :=
  lower_step 134 761 12492 425 10
    (by decide) prime_134 lower_134_12492 upper_134_17

theorem upper_135_17 : Upper (oddPrimorial 135) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 135 by decide)) upper_7_17

theorem lower_136_12492 : Lower (oddPrimorial 136) 12492 405 :=
  lower_step 135 769 12492 415 10
    (by decide) prime_135 lower_135_12492 upper_135_17

theorem upper_136_17 : Upper (oddPrimorial 136) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (show 7 ≤ 136 by decide)) upper_7_17

theorem lower_137_12492 : Lower (oddPrimorial 137) 12492 395 :=
  lower_step 136 773 12492 405 10
    (by decide) prime_136 lower_136_12492 upper_136_17

theorem upper_6_16 : Upper (oddPrimorial 6) 16 9 :=
  upper_base 16 9 wheel_upper_16

theorem upper_137_16 : Upper (oddPrimorial 137) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 137 by decide)) upper_6_16

theorem lower_138_12492 : Lower (oddPrimorial 138) 12492 386 :=
  lower_step 137 787 12492 395 9
    (by decide) prime_137 lower_137_12492 upper_137_16

theorem upper_138_16 : Upper (oddPrimorial 138) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 138 by decide)) upper_6_16

theorem lower_139_12492 : Lower (oddPrimorial 139) 12492 377 :=
  lower_step 138 797 12492 386 9
    (by decide) prime_138 lower_138_12492 upper_138_16

theorem upper_139_16 : Upper (oddPrimorial 139) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 139 by decide)) upper_6_16

theorem lower_140_12492 : Lower (oddPrimorial 140) 12492 368 :=
  lower_step 139 809 12492 377 9
    (by decide) prime_139 lower_139_12492 upper_139_16

theorem upper_140_16 : Upper (oddPrimorial 140) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 140 by decide)) upper_6_16

theorem lower_141_12492 : Lower (oddPrimorial 141) 12492 359 :=
  lower_step 140 811 12492 368 9
    (by decide) prime_140 lower_140_12492 upper_140_16

theorem upper_141_16 : Upper (oddPrimorial 141) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 141 by decide)) upper_6_16

theorem lower_142_12492 : Lower (oddPrimorial 142) 12492 350 :=
  lower_step 141 821 12492 359 9
    (by decide) prime_141 lower_141_12492 upper_141_16

theorem upper_142_16 : Upper (oddPrimorial 142) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 142 by decide)) upper_6_16

theorem lower_143_12492 : Lower (oddPrimorial 143) 12492 341 :=
  lower_step 142 823 12492 350 9
    (by decide) prime_142 lower_142_12492 upper_142_16

theorem upper_143_16 : Upper (oddPrimorial 143) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 143 by decide)) upper_6_16

theorem lower_144_12492 : Lower (oddPrimorial 144) 12492 332 :=
  lower_step 143 827 12492 341 9
    (by decide) prime_143 lower_143_12492 upper_143_16

theorem upper_144_16 : Upper (oddPrimorial 144) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 144 by decide)) upper_6_16

theorem lower_145_12492 : Lower (oddPrimorial 145) 12492 323 :=
  lower_step 144 829 12492 332 9
    (by decide) prime_144 lower_144_12492 upper_144_16

theorem upper_6_15 : Upper (oddPrimorial 6) 15 8 :=
  upper_base 15 8 wheel_upper_15

theorem upper_145_15 : Upper (oddPrimorial 145) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 145 by decide)) upper_6_15

theorem lower_146_12492 : Lower (oddPrimorial 146) 12492 315 :=
  lower_step 145 839 12492 323 8
    (by decide) prime_145 lower_145_12492 upper_145_15

theorem upper_146_15 : Upper (oddPrimorial 146) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 146 by decide)) upper_6_15

theorem lower_147_12492 : Lower (oddPrimorial 147) 12492 307 :=
  lower_step 146 853 12492 315 8
    (by decide) prime_146 lower_146_12492 upper_146_15

theorem upper_147_15 : Upper (oddPrimorial 147) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 147 by decide)) upper_6_15

theorem lower_148_12492 : Lower (oddPrimorial 148) 12492 299 :=
  lower_step 147 857 12492 307 8
    (by decide) prime_147 lower_147_12492 upper_147_15

theorem upper_148_15 : Upper (oddPrimorial 148) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 148 by decide)) upper_6_15

theorem lower_149_12492 : Lower (oddPrimorial 149) 12492 291 :=
  lower_step 148 859 12492 299 8
    (by decide) prime_148 lower_148_12492 upper_148_15

theorem upper_149_15 : Upper (oddPrimorial 149) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 149 by decide)) upper_6_15

theorem lower_150_12492 : Lower (oddPrimorial 150) 12492 283 :=
  lower_step 149 863 12492 291 8
    (by decide) prime_149 lower_149_12492 upper_149_15

theorem upper_150_15 : Upper (oddPrimorial 150) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 150 by decide)) upper_6_15

theorem lower_151_12492 : Lower (oddPrimorial 151) 12492 275 :=
  lower_step 150 877 12492 283 8
    (by decide) prime_150 lower_150_12492 upper_150_15

theorem upper_151_15 : Upper (oddPrimorial 151) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 151 by decide)) upper_6_15

theorem lower_152_12492 : Lower (oddPrimorial 152) 12492 267 :=
  lower_step 151 881 12492 275 8
    (by decide) prime_151 lower_151_12492 upper_151_15

theorem upper_152_15 : Upper (oddPrimorial 152) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 152 by decide)) upper_6_15

theorem lower_153_12492 : Lower (oddPrimorial 153) 12492 259 :=
  lower_step 152 883 12492 267 8
    (by decide) prime_152 lower_152_12492 upper_152_15

theorem upper_153_15 : Upper (oddPrimorial 153) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 153 by decide)) upper_6_15

theorem lower_154_12492 : Lower (oddPrimorial 154) 12492 251 :=
  lower_step 153 887 12492 259 8
    (by decide) prime_153 lower_153_12492 upper_153_15

theorem upper_6_14 : Upper (oddPrimorial 6) 14 8 :=
  upper_base 14 8 wheel_upper_14

theorem upper_154_14 : Upper (oddPrimorial 154) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 154 by decide)) upper_6_14

theorem lower_155_12492 : Lower (oddPrimorial 155) 12492 243 :=
  lower_step 154 907 12492 251 8
    (by decide) prime_154 lower_154_12492 upper_154_14

theorem upper_155_14 : Upper (oddPrimorial 155) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 155 by decide)) upper_6_14

theorem lower_156_12492 : Lower (oddPrimorial 156) 12492 235 :=
  lower_step 155 911 12492 243 8
    (by decide) prime_155 lower_155_12492 upper_155_14

theorem upper_156_14 : Upper (oddPrimorial 156) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 156 by decide)) upper_6_14

theorem lower_157_12492 : Lower (oddPrimorial 157) 12492 227 :=
  lower_step 156 919 12492 235 8
    (by decide) prime_156 lower_156_12492 upper_156_14

theorem upper_157_14 : Upper (oddPrimorial 157) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 157 by decide)) upper_6_14

theorem lower_158_12492 : Lower (oddPrimorial 158) 12492 219 :=
  lower_step 157 929 12492 227 8
    (by decide) prime_157 lower_157_12492 upper_157_14

theorem upper_158_14 : Upper (oddPrimorial 158) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 158 by decide)) upper_6_14

theorem lower_159_12492 : Lower (oddPrimorial 159) 12492 211 :=
  lower_step 158 937 12492 219 8
    (by decide) prime_158 lower_158_12492 upper_158_14

theorem upper_159_14 : Upper (oddPrimorial 159) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 159 by decide)) upper_6_14

theorem lower_160_12492 : Lower (oddPrimorial 160) 12492 203 :=
  lower_step 159 941 12492 211 8
    (by decide) prime_159 lower_159_12492 upper_159_14

theorem upper_160_14 : Upper (oddPrimorial 160) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 160 by decide)) upper_6_14

theorem lower_161_12492 : Lower (oddPrimorial 161) 12492 195 :=
  lower_step 160 947 12492 203 8
    (by decide) prime_160 lower_160_12492 upper_160_14

theorem upper_161_14 : Upper (oddPrimorial 161) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 161 by decide)) upper_6_14

theorem lower_162_12492 : Lower (oddPrimorial 162) 12492 187 :=
  lower_step 161 953 12492 195 8
    (by decide) prime_161 lower_161_12492 upper_161_14

theorem upper_6_13 : Upper (oddPrimorial 6) 13 7 :=
  upper_base 13 7 wheel_upper_13

theorem upper_162_13 : Upper (oddPrimorial 162) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 162 by decide)) upper_6_13

theorem lower_163_12492 : Lower (oddPrimorial 163) 12492 180 :=
  lower_step 162 967 12492 187 7
    (by decide) prime_162 lower_162_12492 upper_162_13

theorem upper_163_13 : Upper (oddPrimorial 163) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 163 by decide)) upper_6_13

theorem lower_164_12492 : Lower (oddPrimorial 164) 12492 173 :=
  lower_step 163 971 12492 180 7
    (by decide) prime_163 lower_163_12492 upper_163_13

theorem upper_164_13 : Upper (oddPrimorial 164) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 164 by decide)) upper_6_13

theorem lower_165_12492 : Lower (oddPrimorial 165) 12492 166 :=
  lower_step 164 977 12492 173 7
    (by decide) prime_164 lower_164_12492 upper_164_13

theorem upper_165_13 : Upper (oddPrimorial 165) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 165 by decide)) upper_6_13

theorem lower_166_12492 : Lower (oddPrimorial 166) 12492 159 :=
  lower_step 165 983 12492 166 7
    (by decide) prime_165 lower_165_12492 upper_165_13

theorem upper_166_13 : Upper (oddPrimorial 166) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 166 by decide)) upper_6_13

theorem lower_167_12492 : Lower (oddPrimorial 167) 12492 152 :=
  lower_step 166 991 12492 159 7
    (by decide) prime_166 lower_166_12492 upper_166_13

theorem upper_167_13 : Upper (oddPrimorial 167) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 167 by decide)) upper_6_13

theorem lower_168_12492 : Lower (oddPrimorial 168) 12492 145 :=
  lower_step 167 997 12492 152 7
    (by decide) prime_167 lower_167_12492 upper_167_13

theorem upper_168_13 : Upper (oddPrimorial 168) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 168 by decide)) upper_6_13

theorem lower_169_12492 : Lower (oddPrimorial 169) 12492 138 :=
  lower_step 168 1009 12492 145 7
    (by decide) prime_168 lower_168_12492 upper_168_13

theorem upper_169_13 : Upper (oddPrimorial 169) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 169 by decide)) upper_6_13

theorem lower_170_12492 : Lower (oddPrimorial 170) 12492 131 :=
  lower_step 169 1013 12492 138 7
    (by decide) prime_169 lower_169_12492 upper_169_13

theorem upper_170_13 : Upper (oddPrimorial 170) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 170 by decide)) upper_6_13

theorem lower_171_12492 : Lower (oddPrimorial 171) 12492 124 :=
  lower_step 170 1019 12492 131 7
    (by decide) prime_170 lower_170_12492 upper_170_13

theorem upper_171_13 : Upper (oddPrimorial 171) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 171 by decide)) upper_6_13

theorem lower_172_12492 : Lower (oddPrimorial 172) 12492 117 :=
  lower_step 171 1021 12492 124 7
    (by decide) prime_171 lower_171_12492 upper_171_13

theorem upper_172_13 : Upper (oddPrimorial 172) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 172 by decide)) upper_6_13

theorem lower_173_12492 : Lower (oddPrimorial 173) 12492 110 :=
  lower_step 172 1031 12492 117 7
    (by decide) prime_172 lower_172_12492 upper_172_13

theorem upper_173_13 : Upper (oddPrimorial 173) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 173 by decide)) upper_6_13

theorem lower_174_12492 : Lower (oddPrimorial 174) 12492 103 :=
  lower_step 173 1033 12492 110 7
    (by decide) prime_173 lower_173_12492 upper_173_13

theorem upper_174_13 : Upper (oddPrimorial 174) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 174 by decide)) upper_6_13

theorem lower_175_12492 : Lower (oddPrimorial 175) 12492 96 :=
  lower_step 174 1039 12492 103 7
    (by decide) prime_174 lower_174_12492 upper_174_13

end JacobsthalH188
