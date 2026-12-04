import H335.Rules
import H335.WheelCheck07
import H335.WheelCheck12
import H335.WheelCheck17


namespace JacobsthalH335
open JacobsthalFormal

theorem lower_6_45831 : Lower (oddPrimorial 6) 45831 17577 :=
  lower_base 45831 297 wheel_lower_786

theorem upper_6_2696 : Upper (oddPrimorial 6) 2696 1039 :=
  upper_base 2696 1039 wheel_upper_2696

theorem lower_7_45831 : Lower (oddPrimorial 7) 45831 16538 :=
  lower_step 6 17 45831 17577 1039
    (by decide) prime_6 lower_6_45831 upper_6_2696

theorem upper_6_2413 : Upper (oddPrimorial 6) 2413 930 :=
  upper_base 2413 930 wheel_upper_2413

theorem lower_6_141 : Lower (oddPrimorial 6) 141 50 :=
  lower_base 141 50 wheel_lower_141

theorem upper_7_2413 : Upper (oddPrimorial 7) 2413 880 :=
  upper_step 6 17 2413 930 50
    (by decide) prime_6 upper_6_2413 lower_6_141

theorem lower_8_45831 : Lower (oddPrimorial 8) 45831 15658 :=
  lower_step 7 19 45831 16538 880
    (by decide) prime_7 lower_7_45831 upper_7_2413

theorem upper_6_1993 : Upper (oddPrimorial 6) 1993 769 :=
  upper_base 1993 769 wheel_upper_1993

theorem lower_6_117 : Lower (oddPrimorial 6) 117 40 :=
  lower_base 117 40 wheel_lower_117

theorem upper_7_1993 : Upper (oddPrimorial 7) 1993 729 :=
  upper_step 6 17 1993 769 40
    (by decide) prime_6 upper_6_1993 lower_6_117

theorem lower_6_104 : Lower (oddPrimorial 6) 104 36 :=
  lower_base 104 36 wheel_lower_104

theorem upper_6_7 : Upper (oddPrimorial 6) 7 5 :=
  upper_base 7 5 wheel_upper_7

theorem lower_7_104 : Lower (oddPrimorial 7) 104 31 :=
  lower_step 6 17 104 36 5
    (by decide) prime_6 lower_6_104 upper_6_7

theorem upper_8_1993 : Upper (oddPrimorial 8) 1993 698 :=
  upper_step 7 19 1993 729 31
    (by decide) prime_7 upper_7_1993 lower_7_104

theorem lower_9_45831 : Lower (oddPrimorial 9) 45831 14960 :=
  lower_step 8 23 45831 15658 698
    (by decide) prime_8 lower_8_45831 upper_8_1993

theorem upper_6_1581 : Upper (oddPrimorial 6) 1581 611 :=
  upper_base 1581 611 wheel_upper_1581

theorem lower_6_93 : Lower (oddPrimorial 6) 93 31 :=
  lower_base 93 31 wheel_lower_93

theorem upper_7_1581 : Upper (oddPrimorial 7) 1581 580 :=
  upper_step 6 17 1581 611 31
    (by decide) prime_6 upper_6_1581 lower_6_93

theorem lower_6_83 : Lower (oddPrimorial 6) 83 27 :=
  lower_base 83 27 wheel_lower_83

theorem upper_6_5 : Upper (oddPrimorial 6) 5 4 :=
  upper_base 5 4 wheel_upper_5

theorem lower_7_83 : Lower (oddPrimorial 7) 83 23 :=
  lower_step 6 17 83 27 4
    (by decide) prime_6 lower_6_83 upper_6_5

theorem upper_8_1581 : Upper (oddPrimorial 8) 1581 557 :=
  upper_step 7 19 1581 580 23
    (by decide) prime_7 upper_7_1581 lower_7_83

theorem lower_6_68 : Lower (oddPrimorial 6) 68 22 :=
  lower_base 68 22 wheel_lower_68

theorem upper_6_4 : Upper (oddPrimorial 6) 4 3 :=
  upper_base 4 3 wheel_upper_4

theorem lower_7_68 : Lower (oddPrimorial 7) 68 19 :=
  lower_step 6 17 68 22 3
    (by decide) prime_6 lower_6_68 upper_6_4

theorem upper_7_4 : Upper (oddPrimorial 7) 4 3 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_4

theorem lower_8_68 : Lower (oddPrimorial 8) 68 16 :=
  lower_step 7 19 68 19 3
    (by decide) prime_7 lower_7_68 upper_7_4

theorem upper_9_1581 : Upper (oddPrimorial 9) 1581 541 :=
  upper_step 8 23 1581 557 16
    (by decide) prime_8 upper_8_1581 lower_8_68

theorem lower_10_45831 : Lower (oddPrimorial 10) 45831 14419 :=
  lower_step 9 29 45831 14960 541
    (by decide) prime_9 lower_9_45831 upper_9_1581

theorem upper_6_1479 : Upper (oddPrimorial 6) 1479 572 :=
  upper_base 1479 572 wheel_upper_1479

theorem lower_6_87 : Lower (oddPrimorial 6) 87 28 :=
  lower_base 87 28 wheel_lower_87

theorem upper_7_1479 : Upper (oddPrimorial 7) 1479 544 :=
  upper_step 6 17 1479 572 28
    (by decide) prime_6 upper_6_1479 lower_6_87

theorem lower_6_77 : Lower (oddPrimorial 6) 77 26 :=
  lower_base 77 26 wheel_lower_77

theorem lower_7_77 : Lower (oddPrimorial 7) 77 22 :=
  lower_step 6 17 77 26 4
    (by decide) prime_6 lower_6_77 upper_6_5

theorem upper_8_1479 : Upper (oddPrimorial 8) 1479 522 :=
  upper_step 7 19 1479 544 22
    (by decide) prime_7 upper_7_1479 lower_7_77

theorem lower_6_64 : Lower (oddPrimorial 6) 64 20 :=
  lower_base 64 20 wheel_lower_64

theorem lower_7_64 : Lower (oddPrimorial 7) 64 17 :=
  lower_step 6 17 64 20 3
    (by decide) prime_6 lower_6_64 upper_6_4

theorem lower_8_64 : Lower (oddPrimorial 8) 64 14 :=
  lower_step 7 19 64 17 3
    (by decide) prime_7 lower_7_64 upper_7_4

theorem upper_9_1479 : Upper (oddPrimorial 9) 1479 508 :=
  upper_step 8 23 1479 522 14
    (by decide) prime_8 upper_8_1479 lower_8_64

theorem lower_6_51 : Lower (oddPrimorial 6) 51 15 :=
  lower_base 51 15 wheel_lower_51

theorem upper_6_3 : Upper (oddPrimorial 6) 3 2 :=
  upper_base 3 2 wheel_upper_3

theorem lower_7_51 : Lower (oddPrimorial 7) 51 13 :=
  lower_step 6 17 51 15 2
    (by decide) prime_6 lower_6_51 upper_6_3

theorem upper_7_3 : Upper (oddPrimorial 7) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 7 by decide)) upper_6_3

theorem lower_8_51 : Lower (oddPrimorial 8) 51 11 :=
  lower_step 7 19 51 13 2
    (by decide) prime_7 lower_7_51 upper_7_3

theorem upper_8_3 : Upper (oddPrimorial 8) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_3

theorem lower_9_51 : Lower (oddPrimorial 9) 51 9 :=
  lower_step 8 23 51 11 2
    (by decide) prime_8 lower_8_51 upper_8_3

theorem upper_10_1479 : Upper (oddPrimorial 10) 1479 499 :=
  upper_step 9 29 1479 508 9
    (by decide) prime_9 upper_9_1479 lower_9_51

theorem lower_11_45831 : Lower (oddPrimorial 11) 45831 13920 :=
  lower_step 10 31 45831 14419 499
    (by decide) prime_10 lower_10_45831 upper_10_1479

theorem upper_6_1239 : Upper (oddPrimorial 6) 1239 480 :=
  upper_base 1239 480 wheel_upper_1239

theorem lower_6_72 : Lower (oddPrimorial 6) 72 23 :=
  lower_base 72 23 wheel_lower_72

theorem upper_7_1239 : Upper (oddPrimorial 7) 1239 457 :=
  upper_step 6 17 1239 480 23
    (by decide) prime_6 upper_6_1239 lower_6_72

theorem lower_6_65 : Lower (oddPrimorial 6) 65 20 :=
  lower_base 65 20 wheel_lower_65

theorem lower_7_65 : Lower (oddPrimorial 7) 65 17 :=
  lower_step 6 17 65 20 3
    (by decide) prime_6 lower_6_65 upper_6_4

theorem upper_8_1239 : Upper (oddPrimorial 8) 1239 440 :=
  upper_step 7 19 1239 457 17
    (by decide) prime_7 upper_7_1239 lower_7_65

theorem lower_6_53 : Lower (oddPrimorial 6) 53 16 :=
  lower_base 53 16 wheel_lower_53

theorem lower_7_53 : Lower (oddPrimorial 7) 53 13 :=
  lower_step 6 17 53 16 3
    (by decide) prime_6 lower_6_53 upper_6_4

theorem lower_8_53 : Lower (oddPrimorial 8) 53 11 :=
  lower_step 7 19 53 13 2
    (by decide) prime_7 lower_7_53 upper_7_3

theorem upper_9_1239 : Upper (oddPrimorial 9) 1239 429 :=
  upper_step 8 23 1239 440 11
    (by decide) prime_8 upper_8_1239 lower_8_53

theorem lower_6_42 : Lower (oddPrimorial 6) 42 12 :=
  lower_base 42 12 wheel_lower_42

theorem lower_7_42 : Lower (oddPrimorial 7) 42 10 :=
  lower_step 6 17 42 12 2
    (by decide) prime_6 lower_6_42 upper_6_3

theorem lower_8_42 : Lower (oddPrimorial 8) 42 8 :=
  lower_step 7 19 42 10 2
    (by decide) prime_7 lower_7_42 upper_7_3

theorem upper_6_2 : Upper (oddPrimorial 6) 2 2 :=
  upper_base 2 2 wheel_upper_2

theorem upper_8_2 : Upper (oddPrimorial 8) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 8 by decide)) upper_6_2

theorem lower_9_42 : Lower (oddPrimorial 9) 42 6 :=
  lower_step 8 23 42 8 2
    (by decide) prime_8 lower_8_42 upper_8_2

theorem upper_10_1239 : Upper (oddPrimorial 10) 1239 423 :=
  upper_step 9 29 1239 429 6
    (by decide) prime_9 upper_9_1239 lower_9_42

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

theorem upper_9_2 : Upper (oddPrimorial 9) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (show 6 ≤ 9 by decide)) upper_6_2

theorem lower_10_39 : Lower (oddPrimorial 10) 39 4 :=
  lower_step 9 29 39 6 2
    (by decide) prime_9 lower_9_39 upper_9_2

theorem upper_11_1239 : Upper (oddPrimorial 11) 1239 419 :=
  upper_step 10 31 1239 423 4
    (by decide) prime_10 upper_10_1239 lower_10_39

theorem lower_12_45831 : Lower (oddPrimorial 12) 45831 13501 :=
  lower_step 11 37 45831 13920 419
    (by decide) prime_11 lower_11_45831 upper_11_1239

theorem upper_6_1118 : Upper (oddPrimorial 6) 1118 434 :=
  upper_base 1118 434 wheel_upper_1118

theorem upper_7_1118 : Upper (oddPrimorial 7) 1118 414 :=
  upper_step 6 17 1118 434 20
    (by decide) prime_6 upper_6_1118 lower_6_65

theorem lower_6_58 : Lower (oddPrimorial 6) 58 17 :=
  lower_base 58 17 wheel_lower_58

theorem lower_7_58 : Lower (oddPrimorial 7) 58 14 :=
  lower_step 6 17 58 17 3
    (by decide) prime_6 lower_6_58 upper_6_4

theorem upper_8_1118 : Upper (oddPrimorial 8) 1118 400 :=
  upper_step 7 19 1118 414 14
    (by decide) prime_7 upper_7_1118 lower_7_58

theorem lower_6_48 : Lower (oddPrimorial 6) 48 15 :=
  lower_base 48 15 wheel_lower_48

theorem lower_7_48 : Lower (oddPrimorial 7) 48 13 :=
  lower_step 6 17 48 15 2
    (by decide) prime_6 lower_6_48 upper_6_3

theorem lower_8_48 : Lower (oddPrimorial 8) 48 11 :=
  lower_step 7 19 48 13 2
    (by decide) prime_7 lower_7_48 upper_7_3

theorem upper_9_1118 : Upper (oddPrimorial 9) 1118 389 :=
  upper_step 8 23 1118 400 11
    (by decide) prime_8 upper_8_1118 lower_8_48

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

theorem upper_10_1118 : Upper (oddPrimorial 10) 1118 384 :=
  upper_step 9 29 1118 389 5
    (by decide) prime_9 upper_9_1118 lower_9_38

theorem lower_6_36 : Lower (oddPrimorial 6) 36 11 :=
  lower_base 36 11 wheel_lower_36

theorem lower_7_36 : Lower (oddPrimorial 7) 36 9 :=
  lower_step 6 17 36 11 2
    (by decide) prime_6 lower_6_36 upper_6_3

theorem lower_8_36 : Lower (oddPrimorial 8) 36 7 :=
  lower_step 7 19 36 9 2
    (by decide) prime_7 lower_7_36 upper_7_2

theorem lower_9_36 : Lower (oddPrimorial 9) 36 5 :=
  lower_step 8 23 36 7 2
    (by decide) prime_8 lower_8_36 upper_8_2

theorem lower_10_36 : Lower (oddPrimorial 10) 36 3 :=
  lower_step 9 29 36 5 2
    (by decide) prime_9 lower_9_36 upper_9_2

theorem upper_11_1118 : Upper (oddPrimorial 11) 1118 381 :=
  upper_step 10 31 1118 384 3
    (by decide) prime_10 upper_10_1118 lower_10_36

theorem lower_11_30 : Lower (oddPrimorial 11) 30 0 :=
  lower_trivial _ _

theorem upper_12_1118 : Upper (oddPrimorial 12) 1118 381 :=
  upper_step 11 37 1118 381 0
    (by decide) prime_11 upper_11_1118 lower_11_30

theorem lower_13_45831 : Lower (oddPrimorial 13) 45831 13120 :=
  lower_step 12 41 45831 13501 381
    (by decide) prime_12 lower_12_45831 upper_12_1118

theorem upper_6_1066 : Upper (oddPrimorial 6) 1066 414 :=
  upper_base 1066 414 wheel_upper_1066

theorem lower_6_62 : Lower (oddPrimorial 6) 62 19 :=
  lower_base 62 19 wheel_lower_62

theorem upper_7_1066 : Upper (oddPrimorial 7) 1066 395 :=
  upper_step 6 17 1066 414 19
    (by decide) prime_6 upper_6_1066 lower_6_62

theorem lower_6_56 : Lower (oddPrimorial 6) 56 16 :=
  lower_base 56 16 wheel_lower_56

theorem lower_7_56 : Lower (oddPrimorial 7) 56 13 :=
  lower_step 6 17 56 16 3
    (by decide) prime_6 lower_6_56 upper_6_4

theorem upper_8_1066 : Upper (oddPrimorial 8) 1066 382 :=
  upper_step 7 19 1066 395 13
    (by decide) prime_7 upper_7_1066 lower_7_56

theorem lower_6_46 : Lower (oddPrimorial 6) 46 13 :=
  lower_base 46 13 wheel_lower_46

theorem lower_7_46 : Lower (oddPrimorial 7) 46 11 :=
  lower_step 6 17 46 13 2
    (by decide) prime_6 lower_6_46 upper_6_3

theorem lower_8_46 : Lower (oddPrimorial 8) 46 9 :=
  lower_step 7 19 46 11 2
    (by decide) prime_7 lower_7_46 upper_7_3

theorem upper_9_1066 : Upper (oddPrimorial 9) 1066 373 :=
  upper_step 8 23 1066 382 9
    (by decide) prime_8 upper_8_1066 lower_8_46

theorem upper_10_1066 : Upper (oddPrimorial 10) 1066 368 :=
  upper_step 9 29 1066 373 5
    (by decide) prime_9 upper_9_1066 lower_9_36

theorem lower_6_34 : Lower (oddPrimorial 6) 34 10 :=
  lower_base 34 10 wheel_lower_34

theorem lower_7_34 : Lower (oddPrimorial 7) 34 8 :=
  lower_step 6 17 34 10 2
    (by decide) prime_6 lower_6_34 upper_6_2

theorem lower_8_34 : Lower (oddPrimorial 8) 34 6 :=
  lower_step 7 19 34 8 2
    (by decide) prime_7 lower_7_34 upper_7_2

theorem lower_9_34 : Lower (oddPrimorial 9) 34 4 :=
  lower_step 8 23 34 6 2
    (by decide) prime_8 lower_8_34 upper_8_2

theorem lower_10_34 : Lower (oddPrimorial 10) 34 2 :=
  lower_step 9 29 34 4 2
    (by decide) prime_9 lower_9_34 upper_9_2

theorem upper_11_1066 : Upper (oddPrimorial 11) 1066 366 :=
  upper_step 10 31 1066 368 2
    (by decide) prime_10 upper_10_1066 lower_10_34

theorem lower_11_28 : Lower (oddPrimorial 11) 28 0 :=
  lower_trivial _ _

theorem upper_12_1066 : Upper (oddPrimorial 12) 1066 366 :=
  upper_step 11 37 1066 366 0
    (by decide) prime_11 upper_11_1066 lower_11_28

theorem lower_12_26 : Lower (oddPrimorial 12) 26 0 :=
  lower_trivial _ _

theorem upper_13_1066 : Upper (oddPrimorial 13) 1066 366 :=
  upper_step 12 41 1066 366 0
    (by decide) prime_12 upper_12_1066 lower_12_26

theorem lower_14_45831 : Lower (oddPrimorial 14) 45831 12754 :=
  lower_step 13 43 45831 13120 366
    (by decide) prime_13 lower_13_45831 upper_13_1066

theorem upper_6_976 : Upper (oddPrimorial 6) 976 379 :=
  upper_base 976 379 wheel_upper_976

theorem lower_6_57 : Lower (oddPrimorial 6) 57 16 :=
  lower_base 57 16 wheel_lower_57

theorem upper_7_976 : Upper (oddPrimorial 7) 976 363 :=
  upper_step 6 17 976 379 16
    (by decide) prime_6 upper_6_976 lower_6_57

theorem upper_8_976 : Upper (oddPrimorial 8) 976 350 :=
  upper_step 7 19 976 363 13
    (by decide) prime_7 upper_7_976 lower_7_51

theorem upper_9_976 : Upper (oddPrimorial 9) 976 342 :=
  upper_step 8 23 976 350 8
    (by decide) prime_8 upper_8_976 lower_8_42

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

theorem upper_10_976 : Upper (oddPrimorial 10) 976 338 :=
  upper_step 9 29 976 342 4
    (by decide) prime_9 upper_9_976 lower_9_33

theorem lower_10_31 : Lower (oddPrimorial 10) 31 0 :=
  lower_trivial _ _

theorem upper_11_976 : Upper (oddPrimorial 11) 976 338 :=
  upper_step 10 31 976 338 0
    (by decide) prime_10 upper_10_976 lower_10_31

theorem lower_11_26 : Lower (oddPrimorial 11) 26 0 :=
  lower_trivial _ _

theorem upper_12_976 : Upper (oddPrimorial 12) 976 338 :=
  upper_step 11 37 976 338 0
    (by decide) prime_11 upper_11_976 lower_11_26

theorem lower_12_23 : Lower (oddPrimorial 12) 23 0 :=
  lower_trivial _ _

theorem upper_13_976 : Upper (oddPrimorial 13) 976 338 :=
  upper_step 12 41 976 338 0
    (by decide) prime_12 upper_12_976 lower_12_23

theorem lower_13_22 : Lower (oddPrimorial 13) 22 0 :=
  lower_trivial _ _

theorem upper_14_976 : Upper (oddPrimorial 14) 976 338 :=
  upper_step 13 43 976 338 0
    (by decide) prime_13 upper_13_976 lower_13_22

theorem lower_15_45831 : Lower (oddPrimorial 15) 45831 12416 :=
  lower_step 14 47 45831 12754 338
    (by decide) prime_14 lower_14_45831 upper_14_976

theorem upper_6_865 : Upper (oddPrimorial 6) 865 337 :=
  upper_base 865 337 wheel_upper_865

theorem lower_6_50 : Lower (oddPrimorial 6) 50 15 :=
  lower_base 50 15 wheel_lower_50

theorem upper_7_865 : Upper (oddPrimorial 7) 865 322 :=
  upper_step 6 17 865 337 15
    (by decide) prime_6 upper_6_865 lower_6_50

theorem lower_6_45 : Lower (oddPrimorial 6) 45 13 :=
  lower_base 45 13 wheel_lower_45

theorem lower_7_45 : Lower (oddPrimorial 7) 45 11 :=
  lower_step 6 17 45 13 2
    (by decide) prime_6 lower_6_45 upper_6_3

theorem upper_8_865 : Upper (oddPrimorial 8) 865 311 :=
  upper_step 7 19 865 322 11
    (by decide) prime_7 upper_7_865 lower_7_45

theorem lower_6_37 : Lower (oddPrimorial 6) 37 11 :=
  lower_base 37 11 wheel_lower_37

theorem lower_7_37 : Lower (oddPrimorial 7) 37 9 :=
  lower_step 6 17 37 11 2
    (by decide) prime_6 lower_6_37 upper_6_3

theorem lower_8_37 : Lower (oddPrimorial 8) 37 7 :=
  lower_step 7 19 37 9 2
    (by decide) prime_7 lower_7_37 upper_7_2

theorem upper_9_865 : Upper (oddPrimorial 9) 865 304 :=
  upper_step 8 23 865 311 7
    (by decide) prime_8 upper_8_865 lower_8_37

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

theorem upper_10_865 : Upper (oddPrimorial 10) 865 302 :=
  upper_step 9 29 865 304 2
    (by decide) prime_9 upper_9_865 lower_9_29

theorem lower_10_27 : Lower (oddPrimorial 10) 27 0 :=
  lower_trivial _ _

theorem upper_11_865 : Upper (oddPrimorial 11) 865 302 :=
  upper_step 10 31 865 302 0
    (by decide) prime_10 upper_10_865 lower_10_27

theorem lower_11_23 : Lower (oddPrimorial 11) 23 0 :=
  lower_trivial _ _

theorem upper_12_865 : Upper (oddPrimorial 12) 865 302 :=
  upper_step 11 37 865 302 0
    (by decide) prime_11 upper_11_865 lower_11_23

theorem lower_12_21 : Lower (oddPrimorial 12) 21 0 :=
  lower_trivial _ _

theorem upper_13_865 : Upper (oddPrimorial 13) 865 302 :=
  upper_step 12 41 865 302 0
    (by decide) prime_12 upper_12_865 lower_12_21

theorem lower_13_20 : Lower (oddPrimorial 13) 20 0 :=
  lower_trivial _ _

theorem upper_14_865 : Upper (oddPrimorial 14) 865 302 :=
  upper_step 13 43 865 302 0
    (by decide) prime_13 upper_13_865 lower_13_20

theorem lower_14_18 : Lower (oddPrimorial 14) 18 0 :=
  lower_trivial _ _

theorem upper_15_865 : Upper (oddPrimorial 15) 865 302 :=
  upper_step 14 47 865 302 0
    (by decide) prime_14 upper_14_865 lower_14_18

theorem lower_16_45831 : Lower (oddPrimorial 16) 45831 12114 :=
  lower_step 15 53 45831 12416 302
    (by decide) prime_15 lower_15_45831 upper_15_865

theorem upper_6_777 : Upper (oddPrimorial 6) 777 302 :=
  upper_base 777 302 wheel_upper_777

theorem upper_7_777 : Upper (oddPrimorial 7) 777 289 :=
  upper_step 6 17 777 302 13
    (by decide) prime_6 upper_6_777 lower_6_45

theorem lower_6_40 : Lower (oddPrimorial 6) 40 12 :=
  lower_base 40 12 wheel_lower_40

theorem lower_7_40 : Lower (oddPrimorial 7) 40 10 :=
  lower_step 6 17 40 12 2
    (by decide) prime_6 lower_6_40 upper_6_3

theorem upper_8_777 : Upper (oddPrimorial 8) 777 279 :=
  upper_step 7 19 777 289 10
    (by decide) prime_7 upper_7_777 lower_7_40

theorem upper_9_777 : Upper (oddPrimorial 9) 777 273 :=
  upper_step 8 23 777 279 6
    (by decide) prime_8 upper_8_777 lower_8_33

theorem lower_9_26 : Lower (oddPrimorial 9) 26 0 :=
  lower_trivial _ _

theorem upper_10_777 : Upper (oddPrimorial 10) 777 273 :=
  upper_step 9 29 777 273 0
    (by decide) prime_9 upper_9_777 lower_9_26

theorem lower_10_25 : Lower (oddPrimorial 10) 25 0 :=
  lower_trivial _ _

theorem upper_11_777 : Upper (oddPrimorial 11) 777 273 :=
  upper_step 10 31 777 273 0
    (by decide) prime_10 upper_10_777 lower_10_25

theorem lower_11_21 : Lower (oddPrimorial 11) 21 0 :=
  lower_trivial _ _

theorem upper_12_777 : Upper (oddPrimorial 12) 777 273 :=
  upper_step 11 37 777 273 0
    (by decide) prime_11 upper_11_777 lower_11_21

theorem lower_12_18 : Lower (oddPrimorial 12) 18 0 :=
  lower_trivial _ _

theorem upper_13_777 : Upper (oddPrimorial 13) 777 273 :=
  upper_step 12 41 777 273 0
    (by decide) prime_12 upper_12_777 lower_12_18

theorem lower_13_18 : Lower (oddPrimorial 13) 18 0 :=
  lower_trivial _ _

theorem upper_14_777 : Upper (oddPrimorial 14) 777 273 :=
  upper_step 13 43 777 273 0
    (by decide) prime_13 upper_13_777 lower_13_18

theorem lower_14_16 : Lower (oddPrimorial 14) 16 0 :=
  lower_trivial _ _

theorem upper_15_777 : Upper (oddPrimorial 15) 777 273 :=
  upper_step 14 47 777 273 0
    (by decide) prime_14 upper_14_777 lower_14_16

theorem lower_15_14 : Lower (oddPrimorial 15) 14 0 :=
  lower_trivial _ _

theorem upper_16_777 : Upper (oddPrimorial 16) 777 273 :=
  upper_step 15 53 777 273 0
    (by decide) prime_15 upper_15_777 lower_15_14

theorem lower_17_45831 : Lower (oddPrimorial 17) 45831 11841 :=
  lower_step 16 59 45831 12114 273
    (by decide) prime_16 lower_16_45831 upper_16_777

theorem upper_6_752 : Upper (oddPrimorial 6) 752 294 :=
  upper_base 752 294 wheel_upper_752

theorem lower_6_44 : Lower (oddPrimorial 6) 44 12 :=
  lower_base 44 12 wheel_lower_44

theorem upper_7_752 : Upper (oddPrimorial 7) 752 282 :=
  upper_step 6 17 752 294 12
    (by decide) prime_6 upper_6_752 lower_6_44

theorem upper_8_752 : Upper (oddPrimorial 8) 752 272 :=
  upper_step 7 19 752 282 10
    (by decide) prime_7 upper_7_752 lower_7_39

theorem lower_6_32 : Lower (oddPrimorial 6) 32 9 :=
  lower_base 32 9 wheel_lower_32

theorem lower_7_32 : Lower (oddPrimorial 7) 32 7 :=
  lower_step 6 17 32 9 2
    (by decide) prime_6 lower_6_32 upper_6_2

theorem lower_8_32 : Lower (oddPrimorial 8) 32 5 :=
  lower_step 7 19 32 7 2
    (by decide) prime_7 lower_7_32 upper_7_2

theorem upper_9_752 : Upper (oddPrimorial 9) 752 267 :=
  upper_step 8 23 752 272 5
    (by decide) prime_8 upper_8_752 lower_8_32

theorem lower_9_25 : Lower (oddPrimorial 9) 25 0 :=
  lower_trivial _ _

theorem upper_10_752 : Upper (oddPrimorial 10) 752 267 :=
  upper_step 9 29 752 267 0
    (by decide) prime_9 upper_9_752 lower_9_25

theorem lower_10_24 : Lower (oddPrimorial 10) 24 0 :=
  lower_trivial _ _

theorem upper_11_752 : Upper (oddPrimorial 11) 752 267 :=
  upper_step 10 31 752 267 0
    (by decide) prime_10 upper_10_752 lower_10_24

theorem lower_11_20 : Lower (oddPrimorial 11) 20 0 :=
  lower_trivial _ _

theorem upper_12_752 : Upper (oddPrimorial 12) 752 267 :=
  upper_step 11 37 752 267 0
    (by decide) prime_11 upper_11_752 lower_11_20

theorem upper_13_752 : Upper (oddPrimorial 13) 752 267 :=
  upper_step 12 41 752 267 0
    (by decide) prime_12 upper_12_752 lower_12_18

theorem lower_13_17 : Lower (oddPrimorial 13) 17 0 :=
  lower_trivial _ _

theorem upper_14_752 : Upper (oddPrimorial 14) 752 267 :=
  upper_step 13 43 752 267 0
    (by decide) prime_13 upper_13_752 lower_13_17

theorem upper_15_752 : Upper (oddPrimorial 15) 752 267 :=
  upper_step 14 47 752 267 0
    (by decide) prime_14 upper_14_752 lower_14_16

theorem upper_16_752 : Upper (oddPrimorial 16) 752 267 :=
  upper_step 15 53 752 267 0
    (by decide) prime_15 upper_15_752 lower_15_14

theorem lower_16_12 : Lower (oddPrimorial 16) 12 0 :=
  lower_trivial _ _

theorem upper_17_752 : Upper (oddPrimorial 17) 752 267 :=
  upper_step 16 59 752 267 0
    (by decide) prime_16 upper_16_752 lower_16_12

theorem lower_18_45831 : Lower (oddPrimorial 18) 45831 11574 :=
  lower_step 17 61 45831 11841 267
    (by decide) prime_17 lower_17_45831 upper_17_752

theorem upper_6_685 : Upper (oddPrimorial 6) 685 268 :=
  upper_base 685 268 wheel_upper_685

theorem upper_7_685 : Upper (oddPrimorial 7) 685 256 :=
  upper_step 6 17 685 268 12
    (by decide) prime_6 upper_6_685 lower_6_40

theorem upper_8_685 : Upper (oddPrimorial 8) 685 247 :=
  upper_step 7 19 685 256 9
    (by decide) prime_7 upper_7_685 lower_7_36

theorem upper_9_685 : Upper (oddPrimorial 9) 685 243 :=
  upper_step 8 23 685 247 4
    (by decide) prime_8 upper_8_685 lower_8_29

theorem lower_9_23 : Lower (oddPrimorial 9) 23 0 :=
  lower_trivial _ _

theorem upper_10_685 : Upper (oddPrimorial 10) 685 243 :=
  upper_step 9 29 685 243 0
    (by decide) prime_9 upper_9_685 lower_9_23

theorem lower_10_22 : Lower (oddPrimorial 10) 22 0 :=
  lower_trivial _ _

theorem upper_11_685 : Upper (oddPrimorial 11) 685 243 :=
  upper_step 10 31 685 243 0
    (by decide) prime_10 upper_10_685 lower_10_22

theorem lower_11_18 : Lower (oddPrimorial 11) 18 0 :=
  lower_trivial _ _

theorem upper_12_685 : Upper (oddPrimorial 12) 685 243 :=
  upper_step 11 37 685 243 0
    (by decide) prime_11 upper_11_685 lower_11_18

theorem lower_12_16 : Lower (oddPrimorial 12) 16 0 :=
  lower_trivial _ _

theorem upper_13_685 : Upper (oddPrimorial 13) 685 243 :=
  upper_step 12 41 685 243 0
    (by decide) prime_12 upper_12_685 lower_12_16

theorem lower_13_15 : Lower (oddPrimorial 13) 15 0 :=
  lower_trivial _ _

theorem upper_14_685 : Upper (oddPrimorial 14) 685 243 :=
  upper_step 13 43 685 243 0
    (by decide) prime_13 upper_13_685 lower_13_15

theorem lower_14_14 : Lower (oddPrimorial 14) 14 0 :=
  lower_trivial _ _

theorem upper_15_685 : Upper (oddPrimorial 15) 685 243 :=
  upper_step 14 47 685 243 0
    (by decide) prime_14 upper_14_685 lower_14_14

theorem lower_15_12 : Lower (oddPrimorial 15) 12 0 :=
  lower_trivial _ _

theorem upper_16_685 : Upper (oddPrimorial 16) 685 243 :=
  upper_step 15 53 685 243 0
    (by decide) prime_15 upper_15_685 lower_15_12

theorem lower_16_11 : Lower (oddPrimorial 16) 11 0 :=
  lower_trivial _ _

theorem upper_17_685 : Upper (oddPrimorial 17) 685 243 :=
  upper_step 16 59 685 243 0
    (by decide) prime_16 upper_16_685 lower_16_11

theorem lower_17_11 : Lower (oddPrimorial 17) 11 0 :=
  lower_trivial _ _

theorem upper_18_685 : Upper (oddPrimorial 18) 685 243 :=
  upper_step 17 61 685 243 0
    (by decide) prime_17 upper_17_685 lower_17_11

theorem lower_19_45831 : Lower (oddPrimorial 19) 45831 11331 :=
  lower_step 18 67 45831 11574 243
    (by decide) prime_18 lower_18_45831 upper_18_685

theorem upper_6_646 : Upper (oddPrimorial 6) 646 253 :=
  upper_base 646 253 wheel_upper_646

theorem upper_7_646 : Upper (oddPrimorial 7) 646 242 :=
  upper_step 6 17 646 253 11
    (by decide) prime_6 upper_6_646 lower_6_38

theorem upper_8_646 : Upper (oddPrimorial 8) 646 234 :=
  upper_step 7 19 646 242 8
    (by decide) prime_7 upper_7_646 lower_7_34

theorem lower_6_28 : Lower (oddPrimorial 6) 28 7 :=
  lower_base 28 7 wheel_lower_28

theorem lower_7_28 : Lower (oddPrimorial 7) 28 5 :=
  lower_step 6 17 28 7 2
    (by decide) prime_6 lower_6_28 upper_6_2

theorem lower_8_28 : Lower (oddPrimorial 8) 28 3 :=
  lower_step 7 19 28 5 2
    (by decide) prime_7 lower_7_28 upper_7_2

theorem upper_9_646 : Upper (oddPrimorial 9) 646 231 :=
  upper_step 8 23 646 234 3
    (by decide) prime_8 upper_8_646 lower_8_28

theorem lower_9_22 : Lower (oddPrimorial 9) 22 0 :=
  lower_trivial _ _

theorem upper_10_646 : Upper (oddPrimorial 10) 646 231 :=
  upper_step 9 29 646 231 0
    (by decide) prime_9 upper_9_646 lower_9_22

theorem lower_10_20 : Lower (oddPrimorial 10) 20 0 :=
  lower_trivial _ _

theorem upper_11_646 : Upper (oddPrimorial 11) 646 231 :=
  upper_step 10 31 646 231 0
    (by decide) prime_10 upper_10_646 lower_10_20

theorem lower_11_17 : Lower (oddPrimorial 11) 17 0 :=
  lower_trivial _ _

theorem upper_12_646 : Upper (oddPrimorial 12) 646 231 :=
  upper_step 11 37 646 231 0
    (by decide) prime_11 upper_11_646 lower_11_17

theorem lower_12_15 : Lower (oddPrimorial 12) 15 0 :=
  lower_trivial _ _

theorem upper_13_646 : Upper (oddPrimorial 13) 646 231 :=
  upper_step 12 41 646 231 0
    (by decide) prime_12 upper_12_646 lower_12_15

theorem upper_14_646 : Upper (oddPrimorial 14) 646 231 :=
  upper_step 13 43 646 231 0
    (by decide) prime_13 upper_13_646 lower_13_15

theorem lower_14_13 : Lower (oddPrimorial 14) 13 0 :=
  lower_trivial _ _

theorem upper_15_646 : Upper (oddPrimorial 15) 646 231 :=
  upper_step 14 47 646 231 0
    (by decide) prime_14 upper_14_646 lower_14_13

theorem upper_16_646 : Upper (oddPrimorial 16) 646 231 :=
  upper_step 15 53 646 231 0
    (by decide) prime_15 upper_15_646 lower_15_12

theorem lower_16_10 : Lower (oddPrimorial 16) 10 0 :=
  lower_trivial _ _

end JacobsthalH335
