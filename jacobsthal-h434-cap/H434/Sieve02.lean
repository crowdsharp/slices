import H434.Sieve01


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_21_893 : Upper (oddPrimorial 21) 893 311 :=
  upper_step 20 73 893 311 0
    (by decide) prime_20 upper_20_893 lower_20_12

theorem lower_21_11 : Lower (oddPrimorial 21) 11 0 :=
  lower_trivial _ _

theorem upper_22_893 : Upper (oddPrimorial 22) 893 311 :=
  upper_step 21 79 893 311 0
    (by decide) prime_21 upper_21_893 lower_21_11

theorem lower_22_10 : Lower (oddPrimorial 22) 10 0 :=
  lower_trivial _ _

theorem upper_23_893 : Upper (oddPrimorial 23) 893 311 :=
  upper_step 22 83 893 311 0
    (by decide) prime_22 upper_22_893 lower_22_10

theorem lower_23_10 : Lower (oddPrimorial 23) 10 0 :=
  lower_trivial _ _

theorem upper_24_893 : Upper (oddPrimorial 24) 893 311 :=
  upper_step 23 89 893 311 0
    (by decide) prime_23 upper_23_893 lower_23_10

theorem lower_25_86553 : Lower (oddPrimorial 25) 86553 19476 :=
  lower_step 24 97 86553 19787 311
    (by decide) prime_24 lower_24_86553 upper_24_893

theorem upper_6_857 : Upper (oddPrimorial 6) 857 335 :=
  upper_base 857 335 wheel_upper_857

theorem upper_7_857 : Upper (oddPrimorial 7) 857 320 :=
  upper_step 6 17 857 335 15
    (by decide) prime_6 upper_6_857 lower_6_50

theorem upper_8_857 : Upper (oddPrimorial 8) 857 309 :=
  upper_step 7 19 857 320 11
    (by decide) prime_7 upper_7_857 lower_7_45

theorem upper_9_857 : Upper (oddPrimorial 9) 857 302 :=
  upper_step 8 23 857 309 7
    (by decide) prime_8 upper_8_857 lower_8_37

theorem lower_6_29 : Lower (oddPrimorial 6) 29 8 :=
  lower_base 29 8 wheel_lower_29

theorem lower_7_29 : Lower (oddPrimorial 7) 29 6 :=
  lower_step 6 17 29 8 2
    (by decide) prime_6 lower_6_29 upper_6_2

theorem lower_8_29 : Lower (oddPrimorial 8) 29 4 :=
  lower_step 7 19 29 6 2
    (by decide) prime_7 lower_7_29 upper_7_2

theorem lower_9_29 : Lower (oddPrimorial 9) 29 2 :=
  lower_step 8 23 29 4 2
    (by decide) prime_8 lower_8_29 upper_8_2

theorem upper_10_857 : Upper (oddPrimorial 10) 857 300 :=
  upper_step 9 29 857 302 2
    (by decide) prime_9 upper_9_857 lower_9_29

theorem lower_10_27 : Lower (oddPrimorial 10) 27 0 :=
  lower_trivial _ _

theorem upper_11_857 : Upper (oddPrimorial 11) 857 300 :=
  upper_step 10 31 857 300 0
    (by decide) prime_10 upper_10_857 lower_10_27

theorem lower_11_23 : Lower (oddPrimorial 11) 23 0 :=
  lower_trivial _ _

theorem upper_12_857 : Upper (oddPrimorial 12) 857 300 :=
  upper_step 11 37 857 300 0
    (by decide) prime_11 upper_11_857 lower_11_23

theorem lower_12_20 : Lower (oddPrimorial 12) 20 0 :=
  lower_trivial _ _

theorem upper_13_857 : Upper (oddPrimorial 13) 857 300 :=
  upper_step 12 41 857 300 0
    (by decide) prime_12 upper_12_857 lower_12_20

theorem lower_13_19 : Lower (oddPrimorial 13) 19 0 :=
  lower_trivial _ _

theorem upper_14_857 : Upper (oddPrimorial 14) 857 300 :=
  upper_step 13 43 857 300 0
    (by decide) prime_13 upper_13_857 lower_13_19

theorem lower_14_18 : Lower (oddPrimorial 14) 18 0 :=
  lower_trivial _ _

theorem upper_15_857 : Upper (oddPrimorial 15) 857 300 :=
  upper_step 14 47 857 300 0
    (by decide) prime_14 upper_14_857 lower_14_18

theorem upper_16_857 : Upper (oddPrimorial 16) 857 300 :=
  upper_step 15 53 857 300 0
    (by decide) prime_15 upper_15_857 lower_15_16

theorem lower_16_14 : Lower (oddPrimorial 16) 14 0 :=
  lower_trivial _ _

theorem upper_17_857 : Upper (oddPrimorial 17) 857 300 :=
  upper_step 16 59 857 300 0
    (by decide) prime_16 upper_16_857 lower_16_14

theorem upper_18_857 : Upper (oddPrimorial 18) 857 300 :=
  upper_step 17 61 857 300 0
    (by decide) prime_17 upper_17_857 lower_17_14

theorem lower_18_12 : Lower (oddPrimorial 18) 12 0 :=
  lower_trivial _ _

theorem upper_19_857 : Upper (oddPrimorial 19) 857 300 :=
  upper_step 18 67 857 300 0
    (by decide) prime_18 upper_18_857 lower_18_12

theorem upper_20_857 : Upper (oddPrimorial 20) 857 300 :=
  upper_step 19 71 857 300 0
    (by decide) prime_19 upper_19_857 lower_19_12

theorem lower_20_11 : Lower (oddPrimorial 20) 11 0 :=
  lower_trivial _ _

theorem upper_21_857 : Upper (oddPrimorial 21) 857 300 :=
  upper_step 20 73 857 300 0
    (by decide) prime_20 upper_20_857 lower_20_11

theorem lower_21_10 : Lower (oddPrimorial 21) 10 0 :=
  lower_trivial _ _

theorem upper_22_857 : Upper (oddPrimorial 22) 857 300 :=
  upper_step 21 79 857 300 0
    (by decide) prime_21 upper_21_857 lower_21_10

theorem upper_23_857 : Upper (oddPrimorial 23) 857 300 :=
  upper_step 22 83 857 300 0
    (by decide) prime_22 upper_22_857 lower_22_10

theorem lower_23_9 : Lower (oddPrimorial 23) 9 0 :=
  lower_trivial _ _

theorem upper_24_857 : Upper (oddPrimorial 24) 857 300 :=
  upper_step 23 89 857 300 0
    (by decide) prime_23 upper_23_857 lower_23_9

theorem lower_24_8 : Lower (oddPrimorial 24) 8 0 :=
  lower_trivial _ _

theorem upper_25_857 : Upper (oddPrimorial 25) 857 300 :=
  upper_step 24 97 857 300 0
    (by decide) prime_24 upper_24_857 lower_24_8

theorem lower_26_86553 : Lower (oddPrimorial 26) 86553 19176 :=
  lower_step 25 101 86553 19476 300
    (by decide) prime_25 lower_25_86553 upper_25_857

theorem upper_6_841 : Upper (oddPrimorial 6) 841 328 :=
  upper_base 841 328 wheel_upper_841

theorem upper_7_841 : Upper (oddPrimorial 7) 841 313 :=
  upper_step 6 17 841 328 15
    (by decide) prime_6 upper_6_841 lower_6_49

theorem upper_8_841 : Upper (oddPrimorial 8) 841 303 :=
  upper_step 7 19 841 313 10
    (by decide) prime_7 upper_7_841 lower_7_44

theorem lower_6_36 : Lower (oddPrimorial 6) 36 11 :=
  lower_base 36 11 wheel_lower_36

theorem lower_7_36 : Lower (oddPrimorial 7) 36 9 :=
  lower_step 6 17 36 11 2
    (by decide) prime_6 lower_6_36 upper_6_3

theorem lower_8_36 : Lower (oddPrimorial 8) 36 7 :=
  lower_step 7 19 36 9 2
    (by decide) prime_7 lower_7_36 upper_7_2

theorem upper_9_841 : Upper (oddPrimorial 9) 841 296 :=
  upper_step 8 23 841 303 7
    (by decide) prime_8 upper_8_841 lower_8_36

theorem upper_10_841 : Upper (oddPrimorial 10) 841 294 :=
  upper_step 9 29 841 296 2
    (by decide) prime_9 upper_9_841 lower_9_29

theorem upper_11_841 : Upper (oddPrimorial 11) 841 294 :=
  upper_step 10 31 841 294 0
    (by decide) prime_10 upper_10_841 lower_10_27

theorem lower_11_22 : Lower (oddPrimorial 11) 22 0 :=
  lower_trivial _ _

theorem upper_12_841 : Upper (oddPrimorial 12) 841 294 :=
  upper_step 11 37 841 294 0
    (by decide) prime_11 upper_11_841 lower_11_22

theorem upper_13_841 : Upper (oddPrimorial 13) 841 294 :=
  upper_step 12 41 841 294 0
    (by decide) prime_12 upper_12_841 lower_12_20

theorem upper_14_841 : Upper (oddPrimorial 14) 841 294 :=
  upper_step 13 43 841 294 0
    (by decide) prime_13 upper_13_841 lower_13_19

theorem lower_14_17 : Lower (oddPrimorial 14) 17 0 :=
  lower_trivial _ _

theorem upper_15_841 : Upper (oddPrimorial 15) 841 294 :=
  upper_step 14 47 841 294 0
    (by decide) prime_14 upper_14_841 lower_14_17

theorem lower_15_15 : Lower (oddPrimorial 15) 15 0 :=
  lower_trivial _ _

theorem upper_16_841 : Upper (oddPrimorial 16) 841 294 :=
  upper_step 15 53 841 294 0
    (by decide) prime_15 upper_15_841 lower_15_15

theorem upper_17_841 : Upper (oddPrimorial 17) 841 294 :=
  upper_step 16 59 841 294 0
    (by decide) prime_16 upper_16_841 lower_16_14

theorem lower_17_13 : Lower (oddPrimorial 17) 13 0 :=
  lower_trivial _ _

theorem upper_18_841 : Upper (oddPrimorial 18) 841 294 :=
  upper_step 17 61 841 294 0
    (by decide) prime_17 upper_17_841 lower_17_13

theorem upper_19_841 : Upper (oddPrimorial 19) 841 294 :=
  upper_step 18 67 841 294 0
    (by decide) prime_18 upper_18_841 lower_18_12

theorem lower_19_11 : Lower (oddPrimorial 19) 11 0 :=
  lower_trivial _ _

theorem upper_20_841 : Upper (oddPrimorial 20) 841 294 :=
  upper_step 19 71 841 294 0
    (by decide) prime_19 upper_19_841 lower_19_11

theorem upper_21_841 : Upper (oddPrimorial 21) 841 294 :=
  upper_step 20 73 841 294 0
    (by decide) prime_20 upper_20_841 lower_20_11

theorem upper_22_841 : Upper (oddPrimorial 22) 841 294 :=
  upper_step 21 79 841 294 0
    (by decide) prime_21 upper_21_841 lower_21_10

theorem upper_23_841 : Upper (oddPrimorial 23) 841 294 :=
  upper_step 22 83 841 294 0
    (by decide) prime_22 upper_22_841 lower_22_10

theorem upper_24_841 : Upper (oddPrimorial 24) 841 294 :=
  upper_step 23 89 841 294 0
    (by decide) prime_23 upper_23_841 lower_23_9

theorem upper_25_841 : Upper (oddPrimorial 25) 841 294 :=
  upper_step 24 97 841 294 0
    (by decide) prime_24 upper_24_841 lower_24_8

theorem lower_25_8 : Lower (oddPrimorial 25) 8 0 :=
  lower_trivial _ _

theorem upper_26_841 : Upper (oddPrimorial 26) 841 294 :=
  upper_step 25 101 841 294 0
    (by decide) prime_25 upper_25_841 lower_25_8

theorem lower_27_86553 : Lower (oddPrimorial 27) 86553 18882 :=
  lower_step 26 103 86553 19176 294
    (by decide) prime_26 lower_26_86553 upper_26_841

theorem upper_6_809 : Upper (oddPrimorial 6) 809 317 :=
  upper_base 809 317 wheel_upper_809

theorem upper_7_809 : Upper (oddPrimorial 7) 809 303 :=
  upper_step 6 17 809 317 14
    (by decide) prime_6 upper_6_809 lower_6_47

theorem upper_8_809 : Upper (oddPrimorial 8) 809 293 :=
  upper_step 7 19 809 303 10
    (by decide) prime_7 upper_7_809 lower_7_42

theorem upper_9_809 : Upper (oddPrimorial 9) 809 287 :=
  upper_step 8 23 809 293 6
    (by decide) prime_8 upper_8_809 lower_8_35

theorem lower_6_27 : Lower (oddPrimorial 6) 27 7 :=
  lower_base 27 7 wheel_lower_27

theorem lower_7_27 : Lower (oddPrimorial 7) 27 5 :=
  lower_step 6 17 27 7 2
    (by decide) prime_6 lower_6_27 upper_6_2

theorem lower_8_27 : Lower (oddPrimorial 8) 27 3 :=
  lower_step 7 19 27 5 2
    (by decide) prime_7 lower_7_27 upper_7_2

theorem lower_9_27 : Lower (oddPrimorial 9) 27 1 :=
  lower_step 8 23 27 3 2
    (by decide) prime_8 lower_8_27 upper_8_2

theorem upper_10_809 : Upper (oddPrimorial 10) 809 286 :=
  upper_step 9 29 809 287 1
    (by decide) prime_9 upper_9_809 lower_9_27

theorem lower_10_26 : Lower (oddPrimorial 10) 26 0 :=
  lower_trivial _ _

theorem upper_11_809 : Upper (oddPrimorial 11) 809 286 :=
  upper_step 10 31 809 286 0
    (by decide) prime_10 upper_10_809 lower_10_26

theorem lower_11_21 : Lower (oddPrimorial 11) 21 0 :=
  lower_trivial _ _

theorem upper_12_809 : Upper (oddPrimorial 12) 809 286 :=
  upper_step 11 37 809 286 0
    (by decide) prime_11 upper_11_809 lower_11_21

theorem lower_12_19 : Lower (oddPrimorial 12) 19 0 :=
  lower_trivial _ _

theorem upper_13_809 : Upper (oddPrimorial 13) 809 286 :=
  upper_step 12 41 809 286 0
    (by decide) prime_12 upper_12_809 lower_12_19

theorem lower_13_18 : Lower (oddPrimorial 13) 18 0 :=
  lower_trivial _ _

theorem upper_14_809 : Upper (oddPrimorial 14) 809 286 :=
  upper_step 13 43 809 286 0
    (by decide) prime_13 upper_13_809 lower_13_18

theorem upper_15_809 : Upper (oddPrimorial 15) 809 286 :=
  upper_step 14 47 809 286 0
    (by decide) prime_14 upper_14_809 lower_14_17

theorem upper_16_809 : Upper (oddPrimorial 16) 809 286 :=
  upper_step 15 53 809 286 0
    (by decide) prime_15 upper_15_809 lower_15_15

theorem lower_16_13 : Lower (oddPrimorial 16) 13 0 :=
  lower_trivial _ _

theorem upper_17_809 : Upper (oddPrimorial 17) 809 286 :=
  upper_step 16 59 809 286 0
    (by decide) prime_16 upper_16_809 lower_16_13

theorem upper_18_809 : Upper (oddPrimorial 18) 809 286 :=
  upper_step 17 61 809 286 0
    (by decide) prime_17 upper_17_809 lower_17_13

theorem upper_19_809 : Upper (oddPrimorial 19) 809 286 :=
  upper_step 18 67 809 286 0
    (by decide) prime_18 upper_18_809 lower_18_12

theorem upper_20_809 : Upper (oddPrimorial 20) 809 286 :=
  upper_step 19 71 809 286 0
    (by decide) prime_19 upper_19_809 lower_19_11

theorem upper_21_809 : Upper (oddPrimorial 21) 809 286 :=
  upper_step 20 73 809 286 0
    (by decide) prime_20 upper_20_809 lower_20_11

theorem upper_22_809 : Upper (oddPrimorial 22) 809 286 :=
  upper_step 21 79 809 286 0
    (by decide) prime_21 upper_21_809 lower_21_10

theorem lower_22_9 : Lower (oddPrimorial 22) 9 0 :=
  lower_trivial _ _

theorem upper_23_809 : Upper (oddPrimorial 23) 809 286 :=
  upper_step 22 83 809 286 0
    (by decide) prime_22 upper_22_809 lower_22_9

theorem upper_24_809 : Upper (oddPrimorial 24) 809 286 :=
  upper_step 23 89 809 286 0
    (by decide) prime_23 upper_23_809 lower_23_9

theorem upper_25_809 : Upper (oddPrimorial 25) 809 286 :=
  upper_step 24 97 809 286 0
    (by decide) prime_24 upper_24_809 lower_24_8

theorem upper_26_809 : Upper (oddPrimorial 26) 809 286 :=
  upper_step 25 101 809 286 0
    (by decide) prime_25 upper_25_809 lower_25_8

theorem lower_26_7 : Lower (oddPrimorial 26) 7 0 :=
  lower_trivial _ _

theorem upper_27_809 : Upper (oddPrimorial 27) 809 286 :=
  upper_step 26 103 809 286 0
    (by decide) prime_26 upper_26_809 lower_26_7

theorem lower_28_86553 : Lower (oddPrimorial 28) 86553 18596 :=
  lower_step 27 107 86553 18882 286
    (by decide) prime_27 lower_27_86553 upper_27_809

theorem upper_6_795 : Upper (oddPrimorial 6) 795 311 :=
  upper_base 795 311 wheel_upper_795

theorem lower_6_46 : Lower (oddPrimorial 6) 46 13 :=
  lower_base 46 13 wheel_lower_46

theorem upper_7_795 : Upper (oddPrimorial 7) 795 298 :=
  upper_step 6 17 795 311 13
    (by decide) prime_6 upper_6_795 lower_6_46

theorem upper_8_795 : Upper (oddPrimorial 8) 795 289 :=
  upper_step 7 19 795 298 9
    (by decide) prime_7 upper_7_795 lower_7_41

theorem lower_6_34 : Lower (oddPrimorial 6) 34 10 :=
  lower_base 34 10 wheel_lower_34

theorem lower_7_34 : Lower (oddPrimorial 7) 34 8 :=
  lower_step 6 17 34 10 2
    (by decide) prime_6 lower_6_34 upper_6_2

theorem lower_8_34 : Lower (oddPrimorial 8) 34 6 :=
  lower_step 7 19 34 8 2
    (by decide) prime_7 lower_7_34 upper_7_2

theorem upper_9_795 : Upper (oddPrimorial 9) 795 283 :=
  upper_step 8 23 795 289 6
    (by decide) prime_8 upper_8_795 lower_8_34

theorem upper_10_795 : Upper (oddPrimorial 10) 795 282 :=
  upper_step 9 29 795 283 1
    (by decide) prime_9 upper_9_795 lower_9_27

theorem lower_10_25 : Lower (oddPrimorial 10) 25 0 :=
  lower_trivial _ _

theorem upper_11_795 : Upper (oddPrimorial 11) 795 282 :=
  upper_step 10 31 795 282 0
    (by decide) prime_10 upper_10_795 lower_10_25

theorem upper_12_795 : Upper (oddPrimorial 12) 795 282 :=
  upper_step 11 37 795 282 0
    (by decide) prime_11 upper_11_795 lower_11_21

theorem upper_13_795 : Upper (oddPrimorial 13) 795 282 :=
  upper_step 12 41 795 282 0
    (by decide) prime_12 upper_12_795 lower_12_19

theorem upper_14_795 : Upper (oddPrimorial 14) 795 282 :=
  upper_step 13 43 795 282 0
    (by decide) prime_13 upper_13_795 lower_13_18

theorem lower_14_16 : Lower (oddPrimorial 14) 16 0 :=
  lower_trivial _ _

theorem upper_15_795 : Upper (oddPrimorial 15) 795 282 :=
  upper_step 14 47 795 282 0
    (by decide) prime_14 upper_14_795 lower_14_16

theorem upper_16_795 : Upper (oddPrimorial 16) 795 282 :=
  upper_step 15 53 795 282 0
    (by decide) prime_15 upper_15_795 lower_15_15

theorem upper_17_795 : Upper (oddPrimorial 17) 795 282 :=
  upper_step 16 59 795 282 0
    (by decide) prime_16 upper_16_795 lower_16_13

theorem upper_18_795 : Upper (oddPrimorial 18) 795 282 :=
  upper_step 17 61 795 282 0
    (by decide) prime_17 upper_17_795 lower_17_13

theorem lower_18_11 : Lower (oddPrimorial 18) 11 0 :=
  lower_trivial _ _

theorem upper_19_795 : Upper (oddPrimorial 19) 795 282 :=
  upper_step 18 67 795 282 0
    (by decide) prime_18 upper_18_795 lower_18_11

theorem upper_20_795 : Upper (oddPrimorial 20) 795 282 :=
  upper_step 19 71 795 282 0
    (by decide) prime_19 upper_19_795 lower_19_11

theorem lower_20_10 : Lower (oddPrimorial 20) 10 0 :=
  lower_trivial _ _

theorem upper_21_795 : Upper (oddPrimorial 21) 795 282 :=
  upper_step 20 73 795 282 0
    (by decide) prime_20 upper_20_795 lower_20_10

theorem upper_22_795 : Upper (oddPrimorial 22) 795 282 :=
  upper_step 21 79 795 282 0
    (by decide) prime_21 upper_21_795 lower_21_10

theorem upper_23_795 : Upper (oddPrimorial 23) 795 282 :=
  upper_step 22 83 795 282 0
    (by decide) prime_22 upper_22_795 lower_22_9

theorem lower_23_8 : Lower (oddPrimorial 23) 8 0 :=
  lower_trivial _ _

theorem upper_24_795 : Upper (oddPrimorial 24) 795 282 :=
  upper_step 23 89 795 282 0
    (by decide) prime_23 upper_23_795 lower_23_8

theorem upper_25_795 : Upper (oddPrimorial 25) 795 282 :=
  upper_step 24 97 795 282 0
    (by decide) prime_24 upper_24_795 lower_24_8

theorem lower_25_7 : Lower (oddPrimorial 25) 7 0 :=
  lower_trivial _ _

theorem upper_26_795 : Upper (oddPrimorial 26) 795 282 :=
  upper_step 25 101 795 282 0
    (by decide) prime_25 upper_25_795 lower_25_7

theorem upper_27_795 : Upper (oddPrimorial 27) 795 282 :=
  upper_step 26 103 795 282 0
    (by decide) prime_26 upper_26_795 lower_26_7

theorem lower_27_7 : Lower (oddPrimorial 27) 7 0 :=
  lower_trivial _ _

theorem upper_28_795 : Upper (oddPrimorial 28) 795 282 :=
  upper_step 27 107 795 282 0
    (by decide) prime_27 upper_27_795 lower_27_7

theorem lower_29_86553 : Lower (oddPrimorial 29) 86553 18314 :=
  lower_step 28 109 86553 18596 282
    (by decide) prime_28 lower_28_86553 upper_28_795

theorem upper_6_766 : Upper (oddPrimorial 6) 766 300 :=
  upper_base 766 300 wheel_upper_766

theorem upper_7_766 : Upper (oddPrimorial 7) 766 287 :=
  upper_step 6 17 766 300 13
    (by decide) prime_6 upper_6_766 lower_6_45

theorem upper_8_766 : Upper (oddPrimorial 8) 766 278 :=
  upper_step 7 19 766 287 9
    (by decide) prime_7 upper_7_766 lower_7_40

theorem upper_9_766 : Upper (oddPrimorial 9) 766 272 :=
  upper_step 8 23 766 278 6
    (by decide) prime_8 upper_8_766 lower_8_33

theorem lower_9_26 : Lower (oddPrimorial 9) 26 0 :=
  lower_trivial _ _

theorem upper_10_766 : Upper (oddPrimorial 10) 766 272 :=
  upper_step 9 29 766 272 0
    (by decide) prime_9 upper_9_766 lower_9_26

theorem lower_10_24 : Lower (oddPrimorial 10) 24 0 :=
  lower_trivial _ _

theorem upper_11_766 : Upper (oddPrimorial 11) 766 272 :=
  upper_step 10 31 766 272 0
    (by decide) prime_10 upper_10_766 lower_10_24

theorem lower_11_20 : Lower (oddPrimorial 11) 20 0 :=
  lower_trivial _ _

theorem upper_12_766 : Upper (oddPrimorial 12) 766 272 :=
  upper_step 11 37 766 272 0
    (by decide) prime_11 upper_11_766 lower_11_20

theorem lower_12_18 : Lower (oddPrimorial 12) 18 0 :=
  lower_trivial _ _

theorem upper_13_766 : Upper (oddPrimorial 13) 766 272 :=
  upper_step 12 41 766 272 0
    (by decide) prime_12 upper_12_766 lower_12_18

theorem lower_13_17 : Lower (oddPrimorial 13) 17 0 :=
  lower_trivial _ _

theorem upper_14_766 : Upper (oddPrimorial 14) 766 272 :=
  upper_step 13 43 766 272 0
    (by decide) prime_13 upper_13_766 lower_13_17

theorem upper_15_766 : Upper (oddPrimorial 15) 766 272 :=
  upper_step 14 47 766 272 0
    (by decide) prime_14 upper_14_766 lower_14_16

theorem lower_15_14 : Lower (oddPrimorial 15) 14 0 :=
  lower_trivial _ _

theorem upper_16_766 : Upper (oddPrimorial 16) 766 272 :=
  upper_step 15 53 766 272 0
    (by decide) prime_15 upper_15_766 lower_15_14

theorem lower_16_12 : Lower (oddPrimorial 16) 12 0 :=
  lower_trivial _ _

theorem upper_17_766 : Upper (oddPrimorial 17) 766 272 :=
  upper_step 16 59 766 272 0
    (by decide) prime_16 upper_16_766 lower_16_12

theorem lower_17_12 : Lower (oddPrimorial 17) 12 0 :=
  lower_trivial _ _

theorem upper_18_766 : Upper (oddPrimorial 18) 766 272 :=
  upper_step 17 61 766 272 0
    (by decide) prime_17 upper_17_766 lower_17_12

theorem upper_19_766 : Upper (oddPrimorial 19) 766 272 :=
  upper_step 18 67 766 272 0
    (by decide) prime_18 upper_18_766 lower_18_11

theorem lower_19_10 : Lower (oddPrimorial 19) 10 0 :=
  lower_trivial _ _

theorem upper_20_766 : Upper (oddPrimorial 20) 766 272 :=
  upper_step 19 71 766 272 0
    (by decide) prime_19 upper_19_766 lower_19_10

theorem upper_21_766 : Upper (oddPrimorial 21) 766 272 :=
  upper_step 20 73 766 272 0
    (by decide) prime_20 upper_20_766 lower_20_10

theorem lower_21_9 : Lower (oddPrimorial 21) 9 0 :=
  lower_trivial _ _

theorem upper_22_766 : Upper (oddPrimorial 22) 766 272 :=
  upper_step 21 79 766 272 0
    (by decide) prime_21 upper_21_766 lower_21_9

theorem upper_23_766 : Upper (oddPrimorial 23) 766 272 :=
  upper_step 22 83 766 272 0
    (by decide) prime_22 upper_22_766 lower_22_9

theorem upper_24_766 : Upper (oddPrimorial 24) 766 272 :=
  upper_step 23 89 766 272 0
    (by decide) prime_23 upper_23_766 lower_23_8

theorem lower_24_7 : Lower (oddPrimorial 24) 7 0 :=
  lower_trivial _ _

theorem upper_25_766 : Upper (oddPrimorial 25) 766 272 :=
  upper_step 24 97 766 272 0
    (by decide) prime_24 upper_24_766 lower_24_7

theorem upper_26_766 : Upper (oddPrimorial 26) 766 272 :=
  upper_step 25 101 766 272 0
    (by decide) prime_25 upper_25_766 lower_25_7

theorem upper_27_766 : Upper (oddPrimorial 27) 766 272 :=
  upper_step 26 103 766 272 0
    (by decide) prime_26 upper_26_766 lower_26_7

theorem upper_28_766 : Upper (oddPrimorial 28) 766 272 :=
  upper_step 27 107 766 272 0
    (by decide) prime_27 upper_27_766 lower_27_7

theorem lower_28_7 : Lower (oddPrimorial 28) 7 0 :=
  lower_trivial _ _

theorem upper_29_766 : Upper (oddPrimorial 29) 766 272 :=
  upper_step 28 109 766 272 0
    (by decide) prime_28 upper_28_766 lower_28_7

theorem lower_30_86553 : Lower (oddPrimorial 30) 86553 18042 :=
  lower_step 29 113 86553 18314 272
    (by decide) prime_29 lower_29_86553 upper_29_766

theorem upper_6_682 : Upper (oddPrimorial 6) 682 268 :=
  upper_base 682 268 wheel_upper_682

theorem upper_7_682 : Upper (oddPrimorial 7) 682 257 :=
  upper_step 6 17 682 268 11
    (by decide) prime_6 upper_6_682 lower_6_40

theorem upper_8_682 : Upper (oddPrimorial 8) 682 249 :=
  upper_step 7 19 682 257 8
    (by decide) prime_7 upper_7_682 lower_7_35

theorem upper_9_682 : Upper (oddPrimorial 9) 682 245 :=
  upper_step 8 23 682 249 4
    (by decide) prime_8 upper_8_682 lower_8_29

theorem lower_9_23 : Lower (oddPrimorial 9) 23 0 :=
  lower_trivial _ _

theorem upper_10_682 : Upper (oddPrimorial 10) 682 245 :=
  upper_step 9 29 682 245 0
    (by decide) prime_9 upper_9_682 lower_9_23

theorem lower_10_22 : Lower (oddPrimorial 10) 22 0 :=
  lower_trivial _ _

theorem upper_11_682 : Upper (oddPrimorial 11) 682 245 :=
  upper_step 10 31 682 245 0
    (by decide) prime_10 upper_10_682 lower_10_22

theorem lower_11_18 : Lower (oddPrimorial 11) 18 0 :=
  lower_trivial _ _

theorem upper_12_682 : Upper (oddPrimorial 12) 682 245 :=
  upper_step 11 37 682 245 0
    (by decide) prime_11 upper_11_682 lower_11_18

theorem lower_12_16 : Lower (oddPrimorial 12) 16 0 :=
  lower_trivial _ _

theorem upper_13_682 : Upper (oddPrimorial 13) 682 245 :=
  upper_step 12 41 682 245 0
    (by decide) prime_12 upper_12_682 lower_12_16

theorem lower_13_15 : Lower (oddPrimorial 13) 15 0 :=
  lower_trivial _ _

theorem upper_14_682 : Upper (oddPrimorial 14) 682 245 :=
  upper_step 13 43 682 245 0
    (by decide) prime_13 upper_13_682 lower_13_15

theorem lower_14_14 : Lower (oddPrimorial 14) 14 0 :=
  lower_trivial _ _

theorem upper_15_682 : Upper (oddPrimorial 15) 682 245 :=
  upper_step 14 47 682 245 0
    (by decide) prime_14 upper_14_682 lower_14_14

theorem lower_15_12 : Lower (oddPrimorial 15) 12 0 :=
  lower_trivial _ _

theorem upper_16_682 : Upper (oddPrimorial 16) 682 245 :=
  upper_step 15 53 682 245 0
    (by decide) prime_15 upper_15_682 lower_15_12

theorem lower_16_11 : Lower (oddPrimorial 16) 11 0 :=
  lower_trivial _ _

theorem upper_17_682 : Upper (oddPrimorial 17) 682 245 :=
  upper_step 16 59 682 245 0
    (by decide) prime_16 upper_16_682 lower_16_11

theorem lower_17_11 : Lower (oddPrimorial 17) 11 0 :=
  lower_trivial _ _

theorem upper_18_682 : Upper (oddPrimorial 18) 682 245 :=
  upper_step 17 61 682 245 0
    (by decide) prime_17 upper_17_682 lower_17_11

theorem lower_18_10 : Lower (oddPrimorial 18) 10 0 :=
  lower_trivial _ _

theorem upper_19_682 : Upper (oddPrimorial 19) 682 245 :=
  upper_step 18 67 682 245 0
    (by decide) prime_18 upper_18_682 lower_18_10

theorem lower_19_9 : Lower (oddPrimorial 19) 9 0 :=
  lower_trivial _ _

theorem upper_20_682 : Upper (oddPrimorial 20) 682 245 :=
  upper_step 19 71 682 245 0
    (by decide) prime_19 upper_19_682 lower_19_9

theorem lower_20_9 : Lower (oddPrimorial 20) 9 0 :=
  lower_trivial _ _

theorem upper_21_682 : Upper (oddPrimorial 21) 682 245 :=
  upper_step 20 73 682 245 0
    (by decide) prime_20 upper_20_682 lower_20_9

theorem lower_21_8 : Lower (oddPrimorial 21) 8 0 :=
  lower_trivial _ _

theorem upper_22_682 : Upper (oddPrimorial 22) 682 245 :=
  upper_step 21 79 682 245 0
    (by decide) prime_21 upper_21_682 lower_21_8

theorem lower_22_8 : Lower (oddPrimorial 22) 8 0 :=
  lower_trivial _ _

theorem upper_23_682 : Upper (oddPrimorial 23) 682 245 :=
  upper_step 22 83 682 245 0
    (by decide) prime_22 upper_22_682 lower_22_8

theorem lower_23_7 : Lower (oddPrimorial 23) 7 0 :=
  lower_trivial _ _

theorem upper_24_682 : Upper (oddPrimorial 24) 682 245 :=
  upper_step 23 89 682 245 0
    (by decide) prime_23 upper_23_682 lower_23_7

theorem upper_25_682 : Upper (oddPrimorial 25) 682 245 :=
  upper_step 24 97 682 245 0
    (by decide) prime_24 upper_24_682 lower_24_7

theorem lower_25_6 : Lower (oddPrimorial 25) 6 0 :=
  lower_trivial _ _

theorem upper_26_682 : Upper (oddPrimorial 26) 682 245 :=
  upper_step 25 101 682 245 0
    (by decide) prime_25 upper_25_682 lower_25_6

theorem lower_26_6 : Lower (oddPrimorial 26) 6 0 :=
  lower_trivial _ _

theorem upper_27_682 : Upper (oddPrimorial 27) 682 245 :=
  upper_step 26 103 682 245 0
    (by decide) prime_26 upper_26_682 lower_26_6

theorem lower_27_6 : Lower (oddPrimorial 27) 6 0 :=
  lower_trivial _ _

theorem upper_28_682 : Upper (oddPrimorial 28) 682 245 :=
  upper_step 27 107 682 245 0
    (by decide) prime_27 upper_27_682 lower_27_6

theorem lower_28_6 : Lower (oddPrimorial 28) 6 0 :=
  lower_trivial _ _

theorem upper_29_682 : Upper (oddPrimorial 29) 682 245 :=
  upper_step 28 109 682 245 0
    (by decide) prime_28 upper_28_682 lower_28_6

theorem lower_29_6 : Lower (oddPrimorial 29) 6 0 :=
  lower_trivial _ _

theorem upper_30_682 : Upper (oddPrimorial 30) 682 245 :=
  upper_step 29 113 682 245 0
    (by decide) prime_29 upper_29_682 lower_29_6

theorem lower_31_86553 : Lower (oddPrimorial 31) 86553 17797 :=
  lower_step 30 127 86553 18042 245
    (by decide) prime_30 lower_30_86553 upper_30_682

theorem upper_6_661 : Upper (oddPrimorial 6) 661 259 :=
  upper_base 661 259 wheel_upper_661

theorem upper_7_661 : Upper (oddPrimorial 7) 661 248 :=
  upper_step 6 17 661 259 11
    (by decide) prime_6 upper_6_661 lower_6_38

theorem upper_8_661 : Upper (oddPrimorial 8) 661 240 :=
  upper_step 7 19 661 248 8
    (by decide) prime_7 upper_7_661 lower_7_34

theorem lower_6_28 : Lower (oddPrimorial 6) 28 7 :=
  lower_base 28 7 wheel_lower_28

theorem lower_7_28 : Lower (oddPrimorial 7) 28 5 :=
  lower_step 6 17 28 7 2
    (by decide) prime_6 lower_6_28 upper_6_2

theorem lower_8_28 : Lower (oddPrimorial 8) 28 3 :=
  lower_step 7 19 28 5 2
    (by decide) prime_7 lower_7_28 upper_7_2

theorem upper_9_661 : Upper (oddPrimorial 9) 661 237 :=
  upper_step 8 23 661 240 3
    (by decide) prime_8 upper_8_661 lower_8_28

theorem lower_9_22 : Lower (oddPrimorial 9) 22 0 :=
  lower_trivial _ _

theorem upper_10_661 : Upper (oddPrimorial 10) 661 237 :=
  upper_step 9 29 661 237 0
    (by decide) prime_9 upper_9_661 lower_9_22

theorem lower_10_21 : Lower (oddPrimorial 10) 21 0 :=
  lower_trivial _ _

theorem upper_11_661 : Upper (oddPrimorial 11) 661 237 :=
  upper_step 10 31 661 237 0
    (by decide) prime_10 upper_10_661 lower_10_21

theorem lower_11_17 : Lower (oddPrimorial 11) 17 0 :=
  lower_trivial _ _

theorem upper_12_661 : Upper (oddPrimorial 12) 661 237 :=
  upper_step 11 37 661 237 0
    (by decide) prime_11 upper_11_661 lower_11_17

theorem upper_13_661 : Upper (oddPrimorial 13) 661 237 :=
  upper_step 12 41 661 237 0
    (by decide) prime_12 upper_12_661 lower_12_16

theorem upper_14_661 : Upper (oddPrimorial 14) 661 237 :=
  upper_step 13 43 661 237 0
    (by decide) prime_13 upper_13_661 lower_13_15

theorem upper_15_661 : Upper (oddPrimorial 15) 661 237 :=
  upper_step 14 47 661 237 0
    (by decide) prime_14 upper_14_661 lower_14_14

theorem upper_16_661 : Upper (oddPrimorial 16) 661 237 :=
  upper_step 15 53 661 237 0
    (by decide) prime_15 upper_15_661 lower_15_12

theorem upper_17_661 : Upper (oddPrimorial 17) 661 237 :=
  upper_step 16 59 661 237 0
    (by decide) prime_16 upper_16_661 lower_16_11

theorem lower_17_10 : Lower (oddPrimorial 17) 10 0 :=
  lower_trivial _ _

theorem upper_18_661 : Upper (oddPrimorial 18) 661 237 :=
  upper_step 17 61 661 237 0
    (by decide) prime_17 upper_17_661 lower_17_10

theorem lower_18_9 : Lower (oddPrimorial 18) 9 0 :=
  lower_trivial _ _

theorem upper_19_661 : Upper (oddPrimorial 19) 661 237 :=
  upper_step 18 67 661 237 0
    (by decide) prime_18 upper_18_661 lower_18_9

theorem upper_20_661 : Upper (oddPrimorial 20) 661 237 :=
  upper_step 19 71 661 237 0
    (by decide) prime_19 upper_19_661 lower_19_9

end JacobsthalH434
