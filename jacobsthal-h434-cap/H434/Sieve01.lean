import H434.Sieve00


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_9_1419 : Upper (oddPrimorial 9) 1419 492 :=
  upper_step 8 23 1419 504 12
    (by decide) prime_8 upper_8_1419 lower_8_61

theorem lower_6_48 : Lower (oddPrimorial 6) 48 14 :=
  lower_base 48 14 wheel_lower_48

theorem lower_7_48 : Lower (oddPrimorial 7) 48 12 :=
  lower_step 6 17 48 14 2
    (by decide) prime_6 lower_6_48 upper_6_3

theorem lower_8_48 : Lower (oddPrimorial 8) 48 10 :=
  lower_step 7 19 48 12 2
    (by decide) prime_7 lower_7_48 upper_7_3

theorem lower_9_48 : Lower (oddPrimorial 9) 48 8 :=
  lower_step 8 23 48 10 2
    (by decide) prime_8 lower_8_48 upper_8_3

theorem upper_10_1419 : Upper (oddPrimorial 10) 1419 484 :=
  upper_step 9 29 1419 492 8
    (by decide) prime_9 upper_9_1419 lower_9_48

theorem lower_6_45 : Lower (oddPrimorial 6) 45 13 :=
  lower_base 45 13 wheel_lower_45

theorem lower_7_45 : Lower (oddPrimorial 7) 45 11 :=
  lower_step 6 17 45 13 2
    (by decide) prime_6 lower_6_45 upper_6_3

theorem lower_8_45 : Lower (oddPrimorial 8) 45 9 :=
  lower_step 7 19 45 11 2
    (by decide) prime_7 lower_7_45 upper_7_3

theorem lower_9_45 : Lower (oddPrimorial 9) 45 7 :=
  lower_step 8 23 45 9 2
    (by decide) prime_8 lower_8_45 upper_8_2

theorem lower_10_45 : Lower (oddPrimorial 10) 45 5 :=
  lower_step 9 29 45 7 2
    (by decide) prime_9 lower_9_45 upper_9_2

theorem upper_11_1419 : Upper (oddPrimorial 11) 1419 479 :=
  upper_step 10 31 1419 484 5
    (by decide) prime_10 upper_10_1419 lower_10_45

theorem lower_6_38 : Lower (oddPrimorial 6) 38 11 :=
  lower_base 38 11 wheel_lower_38

theorem lower_7_38 : Lower (oddPrimorial 7) 38 9 :=
  lower_step 6 17 38 11 2
    (by decide) prime_6 lower_6_38 upper_6_3

theorem upper_7_2 : Upper (oddPrimorial 7) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_2

theorem lower_8_38 : Lower (oddPrimorial 8) 38 7 :=
  lower_step 7 19 38 9 2
    (by decide) prime_7 lower_7_38 upper_7_2

theorem lower_9_38 : Lower (oddPrimorial 9) 38 5 :=
  lower_step 8 23 38 7 2
    (by decide) prime_8 lower_8_38 upper_8_2

theorem lower_10_38 : Lower (oddPrimorial 10) 38 3 :=
  lower_step 9 29 38 5 2
    (by decide) prime_9 lower_9_38 upper_9_2

theorem lower_11_38 : Lower (oddPrimorial 11) 38 1 :=
  lower_step 10 31 38 3 2
    (by decide) prime_10 lower_10_38 upper_10_2

theorem upper_12_1419 : Upper (oddPrimorial 12) 1419 478 :=
  upper_step 11 37 1419 479 1
    (by decide) prime_11 upper_11_1419 lower_11_38

theorem lower_12_34 : Lower (oddPrimorial 12) 34 0 :=
  lower_trivial _ _

theorem upper_13_1419 : Upper (oddPrimorial 13) 1419 478 :=
  upper_step 12 41 1419 478 0
    (by decide) prime_12 upper_12_1419 lower_12_34

theorem lower_13_33 : Lower (oddPrimorial 13) 33 0 :=
  lower_trivial _ _

theorem upper_14_1419 : Upper (oddPrimorial 14) 1419 478 :=
  upper_step 13 43 1419 478 0
    (by decide) prime_13 upper_13_1419 lower_13_33

theorem lower_14_30 : Lower (oddPrimorial 14) 30 0 :=
  lower_trivial _ _

theorem upper_15_1419 : Upper (oddPrimorial 15) 1419 478 :=
  upper_step 14 47 1419 478 0
    (by decide) prime_14 upper_14_1419 lower_14_30

theorem lower_15_26 : Lower (oddPrimorial 15) 26 0 :=
  lower_trivial _ _

theorem upper_16_1419 : Upper (oddPrimorial 16) 1419 478 :=
  upper_step 15 53 1419 478 0
    (by decide) prime_15 upper_15_1419 lower_15_26

theorem lower_16_24 : Lower (oddPrimorial 16) 24 0 :=
  lower_trivial _ _

theorem upper_17_1419 : Upper (oddPrimorial 17) 1419 478 :=
  upper_step 16 59 1419 478 0
    (by decide) prime_16 upper_16_1419 lower_16_24

theorem lower_18_86553 : Lower (oddPrimorial 18) 86553 22114 :=
  lower_step 17 61 86553 22592 478
    (by decide) prime_17 lower_17_86553 upper_17_1419

theorem upper_6_1292 : Upper (oddPrimorial 6) 1292 501 :=
  upper_base 1292 501 wheel_upper_1292

theorem lower_6_76 : Lower (oddPrimorial 6) 76 25 :=
  lower_base 76 25 wheel_lower_76

theorem upper_7_1292 : Upper (oddPrimorial 7) 1292 476 :=
  upper_step 6 17 1292 501 25
    (by decide) prime_6 upper_6_1292 lower_6_76

theorem upper_8_1292 : Upper (oddPrimorial 8) 1292 458 :=
  upper_step 7 19 1292 476 18
    (by decide) prime_7 upper_7_1292 lower_7_68

theorem upper_9_1292 : Upper (oddPrimorial 9) 1292 447 :=
  upper_step 8 23 1292 458 11
    (by decide) prime_8 upper_8_1292 lower_8_56

theorem upper_10_1292 : Upper (oddPrimorial 10) 1292 441 :=
  upper_step 9 29 1292 447 6
    (by decide) prime_9 upper_9_1292 lower_9_44

theorem lower_6_41 : Lower (oddPrimorial 6) 41 11 :=
  lower_base 41 11 wheel_lower_41

theorem lower_7_41 : Lower (oddPrimorial 7) 41 9 :=
  lower_step 6 17 41 11 2
    (by decide) prime_6 lower_6_41 upper_6_3

theorem lower_8_41 : Lower (oddPrimorial 8) 41 7 :=
  lower_step 7 19 41 9 2
    (by decide) prime_7 lower_7_41 upper_7_3

theorem lower_9_41 : Lower (oddPrimorial 9) 41 5 :=
  lower_step 8 23 41 7 2
    (by decide) prime_8 lower_8_41 upper_8_2

theorem lower_10_41 : Lower (oddPrimorial 10) 41 3 :=
  lower_step 9 29 41 5 2
    (by decide) prime_9 lower_9_41 upper_9_2

theorem upper_11_1292 : Upper (oddPrimorial 11) 1292 438 :=
  upper_step 10 31 1292 441 3
    (by decide) prime_10 upper_10_1292 lower_10_41

theorem lower_11_34 : Lower (oddPrimorial 11) 34 0 :=
  lower_trivial _ _

theorem upper_12_1292 : Upper (oddPrimorial 12) 1292 438 :=
  upper_step 11 37 1292 438 0
    (by decide) prime_11 upper_11_1292 lower_11_34

theorem lower_12_31 : Lower (oddPrimorial 12) 31 0 :=
  lower_trivial _ _

theorem upper_13_1292 : Upper (oddPrimorial 13) 1292 438 :=
  upper_step 12 41 1292 438 0
    (by decide) prime_12 upper_12_1292 lower_12_31

theorem lower_13_30 : Lower (oddPrimorial 13) 30 0 :=
  lower_trivial _ _

theorem upper_14_1292 : Upper (oddPrimorial 14) 1292 438 :=
  upper_step 13 43 1292 438 0
    (by decide) prime_13 upper_13_1292 lower_13_30

theorem lower_14_27 : Lower (oddPrimorial 14) 27 0 :=
  lower_trivial _ _

theorem upper_15_1292 : Upper (oddPrimorial 15) 1292 438 :=
  upper_step 14 47 1292 438 0
    (by decide) prime_14 upper_14_1292 lower_14_27

theorem lower_15_24 : Lower (oddPrimorial 15) 24 0 :=
  lower_trivial _ _

theorem upper_16_1292 : Upper (oddPrimorial 16) 1292 438 :=
  upper_step 15 53 1292 438 0
    (by decide) prime_15 upper_15_1292 lower_15_24

theorem lower_16_21 : Lower (oddPrimorial 16) 21 0 :=
  lower_trivial _ _

theorem upper_17_1292 : Upper (oddPrimorial 17) 1292 438 :=
  upper_step 16 59 1292 438 0
    (by decide) prime_16 upper_16_1292 lower_16_21

theorem lower_17_21 : Lower (oddPrimorial 17) 21 0 :=
  lower_trivial _ _

theorem upper_18_1292 : Upper (oddPrimorial 18) 1292 438 :=
  upper_step 17 61 1292 438 0
    (by decide) prime_17 upper_17_1292 lower_17_21

theorem lower_19_86553 : Lower (oddPrimorial 19) 86553 21676 :=
  lower_step 18 67 86553 22114 438
    (by decide) prime_18 lower_18_86553 upper_18_1292

theorem upper_6_1220 : Upper (oddPrimorial 6) 1220 473 :=
  upper_base 1220 473 wheel_upper_1220

theorem upper_7_1220 : Upper (oddPrimorial 7) 1220 450 :=
  upper_step 6 17 1220 473 23
    (by decide) prime_6 upper_6_1220 lower_6_71

theorem upper_8_1220 : Upper (oddPrimorial 8) 1220 433 :=
  upper_step 7 19 1220 450 17
    (by decide) prime_7 upper_7_1220 lower_7_64

theorem lower_6_53 : Lower (oddPrimorial 6) 53 14 :=
  lower_base 53 14 wheel_lower_53

theorem lower_7_53 : Lower (oddPrimorial 7) 53 11 :=
  lower_step 6 17 53 14 3
    (by decide) prime_6 lower_6_53 upper_6_4

theorem lower_8_53 : Lower (oddPrimorial 8) 53 9 :=
  lower_step 7 19 53 11 2
    (by decide) prime_7 lower_7_53 upper_7_3

theorem upper_9_1220 : Upper (oddPrimorial 9) 1220 424 :=
  upper_step 8 23 1220 433 9
    (by decide) prime_8 upper_8_1220 lower_8_53

theorem lower_6_42 : Lower (oddPrimorial 6) 42 12 :=
  lower_base 42 12 wheel_lower_42

theorem lower_7_42 : Lower (oddPrimorial 7) 42 10 :=
  lower_step 6 17 42 12 2
    (by decide) prime_6 lower_6_42 upper_6_3

theorem lower_8_42 : Lower (oddPrimorial 8) 42 8 :=
  lower_step 7 19 42 10 2
    (by decide) prime_7 lower_7_42 upper_7_3

theorem lower_9_42 : Lower (oddPrimorial 9) 42 6 :=
  lower_step 8 23 42 8 2
    (by decide) prime_8 lower_8_42 upper_8_2

theorem upper_10_1220 : Upper (oddPrimorial 10) 1220 418 :=
  upper_step 9 29 1220 424 6
    (by decide) prime_9 upper_9_1220 lower_9_42

theorem upper_11_1220 : Upper (oddPrimorial 11) 1220 414 :=
  upper_step 10 31 1220 418 4
    (by decide) prime_10 upper_10_1220 lower_10_39

theorem lower_11_32 : Lower (oddPrimorial 11) 32 0 :=
  lower_trivial _ _

theorem upper_12_1220 : Upper (oddPrimorial 12) 1220 414 :=
  upper_step 11 37 1220 414 0
    (by decide) prime_11 upper_11_1220 lower_11_32

theorem lower_12_29 : Lower (oddPrimorial 12) 29 0 :=
  lower_trivial _ _

theorem upper_13_1220 : Upper (oddPrimorial 13) 1220 414 :=
  upper_step 12 41 1220 414 0
    (by decide) prime_12 upper_12_1220 lower_12_29

theorem lower_13_28 : Lower (oddPrimorial 13) 28 0 :=
  lower_trivial _ _

theorem upper_14_1220 : Upper (oddPrimorial 14) 1220 414 :=
  upper_step 13 43 1220 414 0
    (by decide) prime_13 upper_13_1220 lower_13_28

theorem lower_14_25 : Lower (oddPrimorial 14) 25 0 :=
  lower_trivial _ _

theorem upper_15_1220 : Upper (oddPrimorial 15) 1220 414 :=
  upper_step 14 47 1220 414 0
    (by decide) prime_14 upper_14_1220 lower_14_25

theorem lower_15_23 : Lower (oddPrimorial 15) 23 0 :=
  lower_trivial _ _

theorem upper_16_1220 : Upper (oddPrimorial 16) 1220 414 :=
  upper_step 15 53 1220 414 0
    (by decide) prime_15 upper_15_1220 lower_15_23

theorem lower_16_20 : Lower (oddPrimorial 16) 20 0 :=
  lower_trivial _ _

theorem upper_17_1220 : Upper (oddPrimorial 17) 1220 414 :=
  upper_step 16 59 1220 414 0
    (by decide) prime_16 upper_16_1220 lower_16_20

theorem lower_17_20 : Lower (oddPrimorial 17) 20 0 :=
  lower_trivial _ _

theorem upper_18_1220 : Upper (oddPrimorial 18) 1220 414 :=
  upper_step 17 61 1220 414 0
    (by decide) prime_17 upper_17_1220 lower_17_20

theorem lower_18_18 : Lower (oddPrimorial 18) 18 0 :=
  lower_trivial _ _

theorem upper_19_1220 : Upper (oddPrimorial 19) 1220 414 :=
  upper_step 18 67 1220 414 0
    (by decide) prime_18 upper_18_1220 lower_18_18

theorem lower_20_86553 : Lower (oddPrimorial 20) 86553 21262 :=
  lower_step 19 71 86553 21676 414
    (by decide) prime_19 lower_19_86553 upper_19_1220

theorem upper_6_1186 : Upper (oddPrimorial 6) 1186 459 :=
  upper_base 1186 459 wheel_upper_1186

theorem upper_7_1186 : Upper (oddPrimorial 7) 1186 437 :=
  upper_step 6 17 1186 459 22
    (by decide) prime_6 upper_6_1186 lower_6_69

theorem lower_6_62 : Lower (oddPrimorial 6) 62 19 :=
  lower_base 62 19 wheel_lower_62

theorem lower_7_62 : Lower (oddPrimorial 7) 62 16 :=
  lower_step 6 17 62 19 3
    (by decide) prime_6 lower_6_62 upper_6_4

theorem upper_8_1186 : Upper (oddPrimorial 8) 1186 421 :=
  upper_step 7 19 1186 437 16
    (by decide) prime_7 upper_7_1186 lower_7_62

theorem lower_6_51 : Lower (oddPrimorial 6) 51 15 :=
  lower_base 51 15 wheel_lower_51

theorem lower_7_51 : Lower (oddPrimorial 7) 51 13 :=
  lower_step 6 17 51 15 2
    (by decide) prime_6 lower_6_51 upper_6_3

theorem lower_8_51 : Lower (oddPrimorial 8) 51 11 :=
  lower_step 7 19 51 13 2
    (by decide) prime_7 lower_7_51 upper_7_3

theorem upper_9_1186 : Upper (oddPrimorial 9) 1186 410 :=
  upper_step 8 23 1186 421 11
    (by decide) prime_8 upper_8_1186 lower_8_51

theorem lower_6_40 : Lower (oddPrimorial 6) 40 11 :=
  lower_base 40 11 wheel_lower_40

theorem lower_7_40 : Lower (oddPrimorial 7) 40 9 :=
  lower_step 6 17 40 11 2
    (by decide) prime_6 lower_6_40 upper_6_3

theorem lower_8_40 : Lower (oddPrimorial 8) 40 7 :=
  lower_step 7 19 40 9 2
    (by decide) prime_7 lower_7_40 upper_7_3

theorem lower_9_40 : Lower (oddPrimorial 9) 40 5 :=
  lower_step 8 23 40 7 2
    (by decide) prime_8 lower_8_40 upper_8_2

theorem upper_10_1186 : Upper (oddPrimorial 10) 1186 405 :=
  upper_step 9 29 1186 410 5
    (by decide) prime_9 upper_9_1186 lower_9_40

theorem upper_11_1186 : Upper (oddPrimorial 11) 1186 402 :=
  upper_step 10 31 1186 405 3
    (by decide) prime_10 upper_10_1186 lower_10_38

theorem upper_12_1186 : Upper (oddPrimorial 12) 1186 402 :=
  upper_step 11 37 1186 402 0
    (by decide) prime_11 upper_11_1186 lower_11_32

theorem lower_12_28 : Lower (oddPrimorial 12) 28 0 :=
  lower_trivial _ _

theorem upper_13_1186 : Upper (oddPrimorial 13) 1186 402 :=
  upper_step 12 41 1186 402 0
    (by decide) prime_12 upper_12_1186 lower_12_28

theorem lower_13_27 : Lower (oddPrimorial 13) 27 0 :=
  lower_trivial _ _

theorem upper_14_1186 : Upper (oddPrimorial 14) 1186 402 :=
  upper_step 13 43 1186 402 0
    (by decide) prime_13 upper_13_1186 lower_13_27

theorem upper_15_1186 : Upper (oddPrimorial 15) 1186 402 :=
  upper_step 14 47 1186 402 0
    (by decide) prime_14 upper_14_1186 lower_14_25

theorem lower_15_22 : Lower (oddPrimorial 15) 22 0 :=
  lower_trivial _ _

theorem upper_16_1186 : Upper (oddPrimorial 16) 1186 402 :=
  upper_step 15 53 1186 402 0
    (by decide) prime_15 upper_15_1186 lower_15_22

theorem upper_17_1186 : Upper (oddPrimorial 17) 1186 402 :=
  upper_step 16 59 1186 402 0
    (by decide) prime_16 upper_16_1186 lower_16_20

theorem lower_17_19 : Lower (oddPrimorial 17) 19 0 :=
  lower_trivial _ _

theorem upper_18_1186 : Upper (oddPrimorial 18) 1186 402 :=
  upper_step 17 61 1186 402 0
    (by decide) prime_17 upper_17_1186 lower_17_19

theorem lower_18_17 : Lower (oddPrimorial 18) 17 0 :=
  lower_trivial _ _

theorem upper_19_1186 : Upper (oddPrimorial 19) 1186 402 :=
  upper_step 18 67 1186 402 0
    (by decide) prime_18 upper_18_1186 lower_18_17

theorem lower_19_16 : Lower (oddPrimorial 19) 16 0 :=
  lower_trivial _ _

theorem upper_20_1186 : Upper (oddPrimorial 20) 1186 402 :=
  upper_step 19 71 1186 402 0
    (by decide) prime_19 upper_19_1186 lower_19_16

theorem lower_21_86553 : Lower (oddPrimorial 21) 86553 20860 :=
  lower_step 20 73 86553 21262 402
    (by decide) prime_20 lower_20_86553 upper_20_1186

theorem upper_6_1096 : Upper (oddPrimorial 6) 1096 425 :=
  upper_base 1096 425 wheel_upper_1096

theorem upper_7_1096 : Upper (oddPrimorial 7) 1096 405 :=
  upper_step 6 17 1096 425 20
    (by decide) prime_6 upper_6_1096 lower_6_64

theorem upper_8_1096 : Upper (oddPrimorial 8) 1096 392 :=
  upper_step 7 19 1096 405 13
    (by decide) prime_7 upper_7_1096 lower_7_57

theorem upper_9_1096 : Upper (oddPrimorial 9) 1096 382 :=
  upper_step 8 23 1096 392 10
    (by decide) prime_8 upper_8_1096 lower_8_47

theorem lower_6_37 : Lower (oddPrimorial 6) 37 11 :=
  lower_base 37 11 wheel_lower_37

theorem lower_7_37 : Lower (oddPrimorial 7) 37 9 :=
  lower_step 6 17 37 11 2
    (by decide) prime_6 lower_6_37 upper_6_3

theorem lower_8_37 : Lower (oddPrimorial 8) 37 7 :=
  lower_step 7 19 37 9 2
    (by decide) prime_7 lower_7_37 upper_7_2

theorem lower_9_37 : Lower (oddPrimorial 9) 37 5 :=
  lower_step 8 23 37 7 2
    (by decide) prime_8 lower_8_37 upper_8_2

theorem upper_10_1096 : Upper (oddPrimorial 10) 1096 377 :=
  upper_step 9 29 1096 382 5
    (by decide) prime_9 upper_9_1096 lower_9_37

theorem lower_6_35 : Lower (oddPrimorial 6) 35 10 :=
  lower_base 35 10 wheel_lower_35

theorem lower_7_35 : Lower (oddPrimorial 7) 35 8 :=
  lower_step 6 17 35 10 2
    (by decide) prime_6 lower_6_35 upper_6_3

theorem lower_8_35 : Lower (oddPrimorial 8) 35 6 :=
  lower_step 7 19 35 8 2
    (by decide) prime_7 lower_7_35 upper_7_2

theorem lower_9_35 : Lower (oddPrimorial 9) 35 4 :=
  lower_step 8 23 35 6 2
    (by decide) prime_8 lower_8_35 upper_8_2

theorem lower_10_35 : Lower (oddPrimorial 10) 35 2 :=
  lower_step 9 29 35 4 2
    (by decide) prime_9 lower_9_35 upper_9_2

theorem upper_11_1096 : Upper (oddPrimorial 11) 1096 375 :=
  upper_step 10 31 1096 377 2
    (by decide) prime_10 upper_10_1096 lower_10_35

theorem lower_11_29 : Lower (oddPrimorial 11) 29 0 :=
  lower_trivial _ _

theorem upper_12_1096 : Upper (oddPrimorial 12) 1096 375 :=
  upper_step 11 37 1096 375 0
    (by decide) prime_11 upper_11_1096 lower_11_29

theorem lower_12_26 : Lower (oddPrimorial 12) 26 0 :=
  lower_trivial _ _

theorem upper_13_1096 : Upper (oddPrimorial 13) 1096 375 :=
  upper_step 12 41 1096 375 0
    (by decide) prime_12 upper_12_1096 lower_12_26

theorem lower_13_25 : Lower (oddPrimorial 13) 25 0 :=
  lower_trivial _ _

theorem upper_14_1096 : Upper (oddPrimorial 14) 1096 375 :=
  upper_step 13 43 1096 375 0
    (by decide) prime_13 upper_13_1096 lower_13_25

theorem lower_14_23 : Lower (oddPrimorial 14) 23 0 :=
  lower_trivial _ _

theorem upper_15_1096 : Upper (oddPrimorial 15) 1096 375 :=
  upper_step 14 47 1096 375 0
    (by decide) prime_14 upper_14_1096 lower_14_23

theorem lower_15_20 : Lower (oddPrimorial 15) 20 0 :=
  lower_trivial _ _

theorem upper_16_1096 : Upper (oddPrimorial 16) 1096 375 :=
  upper_step 15 53 1096 375 0
    (by decide) prime_15 upper_15_1096 lower_15_20

theorem lower_16_18 : Lower (oddPrimorial 16) 18 0 :=
  lower_trivial _ _

theorem upper_17_1096 : Upper (oddPrimorial 17) 1096 375 :=
  upper_step 16 59 1096 375 0
    (by decide) prime_16 upper_16_1096 lower_16_18

theorem lower_17_17 : Lower (oddPrimorial 17) 17 0 :=
  lower_trivial _ _

theorem upper_18_1096 : Upper (oddPrimorial 18) 1096 375 :=
  upper_step 17 61 1096 375 0
    (by decide) prime_17 upper_17_1096 lower_17_17

theorem lower_18_16 : Lower (oddPrimorial 18) 16 0 :=
  lower_trivial _ _

theorem upper_19_1096 : Upper (oddPrimorial 19) 1096 375 :=
  upper_step 18 67 1096 375 0
    (by decide) prime_18 upper_18_1096 lower_18_16

theorem lower_19_15 : Lower (oddPrimorial 19) 15 0 :=
  lower_trivial _ _

theorem upper_20_1096 : Upper (oddPrimorial 20) 1096 375 :=
  upper_step 19 71 1096 375 0
    (by decide) prime_19 upper_19_1096 lower_19_15

theorem lower_20_15 : Lower (oddPrimorial 20) 15 0 :=
  lower_trivial _ _

theorem upper_21_1096 : Upper (oddPrimorial 21) 1096 375 :=
  upper_step 20 73 1096 375 0
    (by decide) prime_20 upper_20_1096 lower_20_15

theorem lower_22_86553 : Lower (oddPrimorial 22) 86553 20485 :=
  lower_step 21 79 86553 20860 375
    (by decide) prime_21 lower_21_86553 upper_21_1096

theorem upper_6_1043 : Upper (oddPrimorial 6) 1043 406 :=
  upper_base 1043 406 wheel_upper_1043

theorem upper_7_1043 : Upper (oddPrimorial 7) 1043 388 :=
  upper_step 6 17 1043 406 18
    (by decide) prime_6 upper_6_1043 lower_6_61

theorem upper_8_1043 : Upper (oddPrimorial 8) 1043 376 :=
  upper_step 7 19 1043 388 12
    (by decide) prime_7 upper_7_1043 lower_7_54

theorem upper_9_1043 : Upper (oddPrimorial 9) 1043 367 :=
  upper_step 8 23 1043 376 9
    (by decide) prime_8 upper_8_1043 lower_8_45

theorem upper_10_1043 : Upper (oddPrimorial 10) 1043 363 :=
  upper_step 9 29 1043 367 4
    (by decide) prime_9 upper_9_1043 lower_9_35

theorem lower_6_33 : Lower (oddPrimorial 6) 33 10 :=
  lower_base 33 10 wheel_lower_33

theorem lower_7_33 : Lower (oddPrimorial 7) 33 8 :=
  lower_step 6 17 33 10 2
    (by decide) prime_6 lower_6_33 upper_6_2

theorem lower_8_33 : Lower (oddPrimorial 8) 33 6 :=
  lower_step 7 19 33 8 2
    (by decide) prime_7 lower_7_33 upper_7_2

theorem lower_9_33 : Lower (oddPrimorial 9) 33 4 :=
  lower_step 8 23 33 6 2
    (by decide) prime_8 lower_8_33 upper_8_2

theorem lower_10_33 : Lower (oddPrimorial 10) 33 2 :=
  lower_step 9 29 33 4 2
    (by decide) prime_9 lower_9_33 upper_9_2

theorem upper_11_1043 : Upper (oddPrimorial 11) 1043 361 :=
  upper_step 10 31 1043 363 2
    (by decide) prime_10 upper_10_1043 lower_10_33

theorem lower_11_28 : Lower (oddPrimorial 11) 28 0 :=
  lower_trivial _ _

theorem upper_12_1043 : Upper (oddPrimorial 12) 1043 361 :=
  upper_step 11 37 1043 361 0
    (by decide) prime_11 upper_11_1043 lower_11_28

theorem lower_12_25 : Lower (oddPrimorial 12) 25 0 :=
  lower_trivial _ _

theorem upper_13_1043 : Upper (oddPrimorial 13) 1043 361 :=
  upper_step 12 41 1043 361 0
    (by decide) prime_12 upper_12_1043 lower_12_25

theorem lower_13_24 : Lower (oddPrimorial 13) 24 0 :=
  lower_trivial _ _

theorem upper_14_1043 : Upper (oddPrimorial 14) 1043 361 :=
  upper_step 13 43 1043 361 0
    (by decide) prime_13 upper_13_1043 lower_13_24

theorem lower_14_22 : Lower (oddPrimorial 14) 22 0 :=
  lower_trivial _ _

theorem upper_15_1043 : Upper (oddPrimorial 15) 1043 361 :=
  upper_step 14 47 1043 361 0
    (by decide) prime_14 upper_14_1043 lower_14_22

theorem lower_15_19 : Lower (oddPrimorial 15) 19 0 :=
  lower_trivial _ _

theorem upper_16_1043 : Upper (oddPrimorial 16) 1043 361 :=
  upper_step 15 53 1043 361 0
    (by decide) prime_15 upper_15_1043 lower_15_19

theorem lower_16_17 : Lower (oddPrimorial 16) 17 0 :=
  lower_trivial _ _

theorem upper_17_1043 : Upper (oddPrimorial 17) 1043 361 :=
  upper_step 16 59 1043 361 0
    (by decide) prime_16 upper_16_1043 lower_16_17

theorem upper_18_1043 : Upper (oddPrimorial 18) 1043 361 :=
  upper_step 17 61 1043 361 0
    (by decide) prime_17 upper_17_1043 lower_17_17

theorem lower_18_15 : Lower (oddPrimorial 18) 15 0 :=
  lower_trivial _ _

theorem upper_19_1043 : Upper (oddPrimorial 19) 1043 361 :=
  upper_step 18 67 1043 361 0
    (by decide) prime_18 upper_18_1043 lower_18_15

theorem lower_19_14 : Lower (oddPrimorial 19) 14 0 :=
  lower_trivial _ _

theorem upper_20_1043 : Upper (oddPrimorial 20) 1043 361 :=
  upper_step 19 71 1043 361 0
    (by decide) prime_19 upper_19_1043 lower_19_14

theorem lower_20_14 : Lower (oddPrimorial 20) 14 0 :=
  lower_trivial _ _

theorem upper_21_1043 : Upper (oddPrimorial 21) 1043 361 :=
  upper_step 20 73 1043 361 0
    (by decide) prime_20 upper_20_1043 lower_20_14

theorem lower_21_13 : Lower (oddPrimorial 21) 13 0 :=
  lower_trivial _ _

theorem upper_22_1043 : Upper (oddPrimorial 22) 1043 361 :=
  upper_step 21 79 1043 361 0
    (by decide) prime_21 upper_21_1043 lower_21_13

theorem lower_23_86553 : Lower (oddPrimorial 23) 86553 20124 :=
  lower_step 22 83 86553 20485 361
    (by decide) prime_22 lower_22_86553 upper_22_1043

theorem upper_6_973 : Upper (oddPrimorial 6) 973 378 :=
  upper_base 973 378 wheel_upper_973

theorem upper_7_973 : Upper (oddPrimorial 7) 973 362 :=
  upper_step 6 17 973 378 16
    (by decide) prime_6 upper_6_973 lower_6_57

theorem upper_8_973 : Upper (oddPrimorial 8) 973 349 :=
  upper_step 7 19 973 362 13
    (by decide) prime_7 upper_7_973 lower_7_51

theorem upper_9_973 : Upper (oddPrimorial 9) 973 341 :=
  upper_step 8 23 973 349 8
    (by decide) prime_8 upper_8_973 lower_8_42

theorem upper_10_973 : Upper (oddPrimorial 10) 973 337 :=
  upper_step 9 29 973 341 4
    (by decide) prime_9 upper_9_973 lower_9_33

theorem lower_10_31 : Lower (oddPrimorial 10) 31 0 :=
  lower_trivial _ _

theorem upper_11_973 : Upper (oddPrimorial 11) 973 337 :=
  upper_step 10 31 973 337 0
    (by decide) prime_10 upper_10_973 lower_10_31

theorem lower_11_26 : Lower (oddPrimorial 11) 26 0 :=
  lower_trivial _ _

theorem upper_12_973 : Upper (oddPrimorial 12) 973 337 :=
  upper_step 11 37 973 337 0
    (by decide) prime_11 upper_11_973 lower_11_26

theorem lower_12_23 : Lower (oddPrimorial 12) 23 0 :=
  lower_trivial _ _

theorem upper_13_973 : Upper (oddPrimorial 13) 973 337 :=
  upper_step 12 41 973 337 0
    (by decide) prime_12 upper_12_973 lower_12_23

theorem lower_13_22 : Lower (oddPrimorial 13) 22 0 :=
  lower_trivial _ _

theorem upper_14_973 : Upper (oddPrimorial 14) 973 337 :=
  upper_step 13 43 973 337 0
    (by decide) prime_13 upper_13_973 lower_13_22

theorem lower_14_20 : Lower (oddPrimorial 14) 20 0 :=
  lower_trivial _ _

theorem upper_15_973 : Upper (oddPrimorial 15) 973 337 :=
  upper_step 14 47 973 337 0
    (by decide) prime_14 upper_14_973 lower_14_20

theorem lower_15_18 : Lower (oddPrimorial 15) 18 0 :=
  lower_trivial _ _

theorem upper_16_973 : Upper (oddPrimorial 16) 973 337 :=
  upper_step 15 53 973 337 0
    (by decide) prime_15 upper_15_973 lower_15_18

theorem lower_16_16 : Lower (oddPrimorial 16) 16 0 :=
  lower_trivial _ _

theorem upper_17_973 : Upper (oddPrimorial 17) 973 337 :=
  upper_step 16 59 973 337 0
    (by decide) prime_16 upper_16_973 lower_16_16

theorem lower_17_15 : Lower (oddPrimorial 17) 15 0 :=
  lower_trivial _ _

theorem upper_18_973 : Upper (oddPrimorial 18) 973 337 :=
  upper_step 17 61 973 337 0
    (by decide) prime_17 upper_17_973 lower_17_15

theorem lower_18_14 : Lower (oddPrimorial 18) 14 0 :=
  lower_trivial _ _

theorem upper_19_973 : Upper (oddPrimorial 19) 973 337 :=
  upper_step 18 67 973 337 0
    (by decide) prime_18 upper_18_973 lower_18_14

theorem lower_19_13 : Lower (oddPrimorial 19) 13 0 :=
  lower_trivial _ _

theorem upper_20_973 : Upper (oddPrimorial 20) 973 337 :=
  upper_step 19 71 973 337 0
    (by decide) prime_19 upper_19_973 lower_19_13

theorem lower_20_13 : Lower (oddPrimorial 20) 13 0 :=
  lower_trivial _ _

theorem upper_21_973 : Upper (oddPrimorial 21) 973 337 :=
  upper_step 20 73 973 337 0
    (by decide) prime_20 upper_20_973 lower_20_13

theorem lower_21_12 : Lower (oddPrimorial 21) 12 0 :=
  lower_trivial _ _

theorem upper_22_973 : Upper (oddPrimorial 22) 973 337 :=
  upper_step 21 79 973 337 0
    (by decide) prime_21 upper_21_973 lower_21_12

theorem lower_22_11 : Lower (oddPrimorial 22) 11 0 :=
  lower_trivial _ _

theorem upper_23_973 : Upper (oddPrimorial 23) 973 337 :=
  upper_step 22 83 973 337 0
    (by decide) prime_22 upper_22_973 lower_22_11

theorem lower_24_86553 : Lower (oddPrimorial 24) 86553 19787 :=
  lower_step 23 89 86553 20124 337
    (by decide) prime_23 lower_23_86553 upper_23_973

theorem upper_6_893 : Upper (oddPrimorial 6) 893 347 :=
  upper_base 893 347 wheel_upper_893

theorem upper_7_893 : Upper (oddPrimorial 7) 893 332 :=
  upper_step 6 17 893 347 15
    (by decide) prime_6 upper_6_893 lower_6_52

theorem upper_8_893 : Upper (oddPrimorial 8) 893 320 :=
  upper_step 7 19 893 332 12
    (by decide) prime_7 upper_7_893 lower_7_47

theorem upper_9_893 : Upper (oddPrimorial 9) 893 313 :=
  upper_step 8 23 893 320 7
    (by decide) prime_8 upper_8_893 lower_8_38

theorem lower_6_30 : Lower (oddPrimorial 6) 30 8 :=
  lower_base 30 8 wheel_lower_30

theorem lower_7_30 : Lower (oddPrimorial 7) 30 6 :=
  lower_step 6 17 30 8 2
    (by decide) prime_6 lower_6_30 upper_6_2

theorem lower_8_30 : Lower (oddPrimorial 8) 30 4 :=
  lower_step 7 19 30 6 2
    (by decide) prime_7 lower_7_30 upper_7_2

theorem lower_9_30 : Lower (oddPrimorial 9) 30 2 :=
  lower_step 8 23 30 4 2
    (by decide) prime_8 lower_8_30 upper_8_2

theorem upper_10_893 : Upper (oddPrimorial 10) 893 311 :=
  upper_step 9 29 893 313 2
    (by decide) prime_9 upper_9_893 lower_9_30

theorem lower_10_28 : Lower (oddPrimorial 10) 28 0 :=
  lower_trivial _ _

theorem upper_11_893 : Upper (oddPrimorial 11) 893 311 :=
  upper_step 10 31 893 311 0
    (by decide) prime_10 upper_10_893 lower_10_28

theorem lower_11_24 : Lower (oddPrimorial 11) 24 0 :=
  lower_trivial _ _

theorem upper_12_893 : Upper (oddPrimorial 12) 893 311 :=
  upper_step 11 37 893 311 0
    (by decide) prime_11 upper_11_893 lower_11_24

theorem lower_12_21 : Lower (oddPrimorial 12) 21 0 :=
  lower_trivial _ _

theorem upper_13_893 : Upper (oddPrimorial 13) 893 311 :=
  upper_step 12 41 893 311 0
    (by decide) prime_12 upper_12_893 lower_12_21

theorem lower_13_20 : Lower (oddPrimorial 13) 20 0 :=
  lower_trivial _ _

theorem upper_14_893 : Upper (oddPrimorial 14) 893 311 :=
  upper_step 13 43 893 311 0
    (by decide) prime_13 upper_13_893 lower_13_20

theorem lower_14_19 : Lower (oddPrimorial 14) 19 0 :=
  lower_trivial _ _

theorem upper_15_893 : Upper (oddPrimorial 15) 893 311 :=
  upper_step 14 47 893 311 0
    (by decide) prime_14 upper_14_893 lower_14_19

theorem lower_15_16 : Lower (oddPrimorial 15) 16 0 :=
  lower_trivial _ _

theorem upper_16_893 : Upper (oddPrimorial 16) 893 311 :=
  upper_step 15 53 893 311 0
    (by decide) prime_15 upper_15_893 lower_15_16

theorem lower_16_15 : Lower (oddPrimorial 16) 15 0 :=
  lower_trivial _ _

theorem upper_17_893 : Upper (oddPrimorial 17) 893 311 :=
  upper_step 16 59 893 311 0
    (by decide) prime_16 upper_16_893 lower_16_15

theorem lower_17_14 : Lower (oddPrimorial 17) 14 0 :=
  lower_trivial _ _

theorem upper_18_893 : Upper (oddPrimorial 18) 893 311 :=
  upper_step 17 61 893 311 0
    (by decide) prime_17 upper_17_893 lower_17_14

theorem lower_18_13 : Lower (oddPrimorial 18) 13 0 :=
  lower_trivial _ _

theorem upper_19_893 : Upper (oddPrimorial 19) 893 311 :=
  upper_step 18 67 893 311 0
    (by decide) prime_18 upper_18_893 lower_18_13

theorem lower_19_12 : Lower (oddPrimorial 19) 12 0 :=
  lower_trivial _ _

theorem upper_20_893 : Upper (oddPrimorial 20) 893 311 :=
  upper_step 19 71 893 311 0
    (by decide) prime_19 upper_19_893 lower_19_12

theorem lower_20_12 : Lower (oddPrimorial 20) 12 0 :=
  lower_trivial _ _

end JacobsthalH434
