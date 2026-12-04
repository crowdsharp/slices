import H188.Sieve02


namespace JacobsthalH188
open JacobsthalFormal

theorem upper_11_57 : Upper (oddPrimorial 11) 57 25 :=
  upper_step 10 31 57 25 0
    (by decide) prime_10 upper_10_57 lower_10_1

theorem upper_12_57 : Upper (oddPrimorial 12) 57 25 :=
  upper_step 11 37 57 25 0
    (by decide) prime_11 upper_11_57 lower_11_1

theorem upper_13_57 : Upper (oddPrimorial 13) 57 25 :=
  upper_step 12 41 57 25 0
    (by decide) prime_12 upper_12_57 lower_12_1

theorem upper_14_57 : Upper (oddPrimorial 14) 57 25 :=
  upper_step 13 43 57 25 0
    (by decide) prime_13 upper_13_57 lower_13_1

theorem upper_15_57 : Upper (oddPrimorial 15) 57 25 :=
  upper_step 14 47 57 25 0
    (by decide) prime_14 upper_14_57 lower_14_1

theorem upper_16_57 : Upper (oddPrimorial 16) 57 25 :=
  upper_step 15 53 57 25 0
    (by decide) prime_15 upper_15_57 lower_15_1

theorem upper_47_57 : Upper (oddPrimorial 47) 57 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 47 by decide)) upper_16_57

theorem lower_48_12492 : Lower (oddPrimorial 48) 12492 1715 :=
  lower_step 47 223 12492 1740 25
    (by decide) prime_47 lower_47_12492 upper_47_57

theorem upper_6_56 : Upper (oddPrimorial 6) 56 25 :=
  upper_base 56 25 wheel_upper_56

theorem upper_7_56 : Upper (oddPrimorial 7) 56 25 :=
  upper_step 6 17 56 25 0
    (by decide) prime_6 upper_6_56 lower_6_3

theorem lower_7_2 : Lower (oddPrimorial 7) 2 0 :=
  lower_trivial _ _

theorem upper_8_56 : Upper (oddPrimorial 8) 56 25 :=
  upper_step 7 19 56 25 0
    (by decide) prime_7 upper_7_56 lower_7_2

theorem upper_9_56 : Upper (oddPrimorial 9) 56 25 :=
  upper_step 8 23 56 25 0
    (by decide) prime_8 upper_8_56 lower_8_2

theorem upper_10_56 : Upper (oddPrimorial 10) 56 25 :=
  upper_step 9 29 56 25 0
    (by decide) prime_9 upper_9_56 lower_9_1

theorem upper_11_56 : Upper (oddPrimorial 11) 56 25 :=
  upper_step 10 31 56 25 0
    (by decide) prime_10 upper_10_56 lower_10_1

theorem upper_12_56 : Upper (oddPrimorial 12) 56 25 :=
  upper_step 11 37 56 25 0
    (by decide) prime_11 upper_11_56 lower_11_1

theorem upper_13_56 : Upper (oddPrimorial 13) 56 25 :=
  upper_step 12 41 56 25 0
    (by decide) prime_12 upper_12_56 lower_12_1

theorem upper_14_56 : Upper (oddPrimorial 14) 56 25 :=
  upper_step 13 43 56 25 0
    (by decide) prime_13 upper_13_56 lower_13_1

theorem upper_15_56 : Upper (oddPrimorial 15) 56 25 :=
  upper_step 14 47 56 25 0
    (by decide) prime_14 upper_14_56 lower_14_1

theorem upper_16_56 : Upper (oddPrimorial 16) 56 25 :=
  upper_step 15 53 56 25 0
    (by decide) prime_15 upper_15_56 lower_15_1

theorem upper_48_56 : Upper (oddPrimorial 48) 56 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 48 by decide)) upper_16_56

theorem lower_49_12492 : Lower (oddPrimorial 49) 12492 1690 :=
  lower_step 48 227 12492 1715 25
    (by decide) prime_48 lower_48_12492 upper_48_56

theorem upper_6_55 : Upper (oddPrimorial 6) 55 25 :=
  upper_base 55 25 wheel_upper_55

theorem upper_7_55 : Upper (oddPrimorial 7) 55 25 :=
  upper_step 6 17 55 25 0
    (by decide) prime_6 upper_6_55 lower_6_3

theorem upper_8_55 : Upper (oddPrimorial 8) 55 25 :=
  upper_step 7 19 55 25 0
    (by decide) prime_7 upper_7_55 lower_7_2

theorem upper_9_55 : Upper (oddPrimorial 9) 55 25 :=
  upper_step 8 23 55 25 0
    (by decide) prime_8 upper_8_55 lower_8_2

theorem upper_10_55 : Upper (oddPrimorial 10) 55 25 :=
  upper_step 9 29 55 25 0
    (by decide) prime_9 upper_9_55 lower_9_1

theorem upper_11_55 : Upper (oddPrimorial 11) 55 25 :=
  upper_step 10 31 55 25 0
    (by decide) prime_10 upper_10_55 lower_10_1

theorem upper_12_55 : Upper (oddPrimorial 12) 55 25 :=
  upper_step 11 37 55 25 0
    (by decide) prime_11 upper_11_55 lower_11_1

theorem upper_13_55 : Upper (oddPrimorial 13) 55 25 :=
  upper_step 12 41 55 25 0
    (by decide) prime_12 upper_12_55 lower_12_1

theorem upper_14_55 : Upper (oddPrimorial 14) 55 25 :=
  upper_step 13 43 55 25 0
    (by decide) prime_13 upper_13_55 lower_13_1

theorem upper_15_55 : Upper (oddPrimorial 15) 55 25 :=
  upper_step 14 47 55 25 0
    (by decide) prime_14 upper_14_55 lower_14_1

theorem upper_16_55 : Upper (oddPrimorial 16) 55 25 :=
  upper_step 15 53 55 25 0
    (by decide) prime_15 upper_15_55 lower_15_1

theorem upper_49_55 : Upper (oddPrimorial 49) 55 25 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 49 by decide)) upper_16_55

theorem lower_50_12492 : Lower (oddPrimorial 50) 12492 1665 :=
  lower_step 49 229 12492 1690 25
    (by decide) prime_49 lower_49_12492 upper_49_55

theorem upper_6_54 : Upper (oddPrimorial 6) 54 24 :=
  upper_base 54 24 wheel_upper_54

theorem upper_7_54 : Upper (oddPrimorial 7) 54 24 :=
  upper_step 6 17 54 24 0
    (by decide) prime_6 upper_6_54 lower_6_3

theorem upper_8_54 : Upper (oddPrimorial 8) 54 24 :=
  upper_step 7 19 54 24 0
    (by decide) prime_7 upper_7_54 lower_7_2

theorem upper_9_54 : Upper (oddPrimorial 9) 54 24 :=
  upper_step 8 23 54 24 0
    (by decide) prime_8 upper_8_54 lower_8_2

theorem upper_10_54 : Upper (oddPrimorial 10) 54 24 :=
  upper_step 9 29 54 24 0
    (by decide) prime_9 upper_9_54 lower_9_1

theorem upper_11_54 : Upper (oddPrimorial 11) 54 24 :=
  upper_step 10 31 54 24 0
    (by decide) prime_10 upper_10_54 lower_10_1

theorem upper_12_54 : Upper (oddPrimorial 12) 54 24 :=
  upper_step 11 37 54 24 0
    (by decide) prime_11 upper_11_54 lower_11_1

theorem upper_13_54 : Upper (oddPrimorial 13) 54 24 :=
  upper_step 12 41 54 24 0
    (by decide) prime_12 upper_12_54 lower_12_1

theorem upper_14_54 : Upper (oddPrimorial 14) 54 24 :=
  upper_step 13 43 54 24 0
    (by decide) prime_13 upper_13_54 lower_13_1

theorem upper_15_54 : Upper (oddPrimorial 15) 54 24 :=
  upper_step 14 47 54 24 0
    (by decide) prime_14 upper_14_54 lower_14_1

theorem upper_16_54 : Upper (oddPrimorial 16) 54 24 :=
  upper_step 15 53 54 24 0
    (by decide) prime_15 upper_15_54 lower_15_1

theorem upper_50_54 : Upper (oddPrimorial 50) 54 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 50 by decide)) upper_16_54

theorem lower_51_12492 : Lower (oddPrimorial 51) 12492 1641 :=
  lower_step 50 233 12492 1665 24
    (by decide) prime_50 lower_50_12492 upper_50_54

theorem upper_6_53 : Upper (oddPrimorial 6) 53 24 :=
  upper_base 53 24 wheel_upper_53

theorem upper_7_53 : Upper (oddPrimorial 7) 53 24 :=
  upper_step 6 17 53 24 0
    (by decide) prime_6 upper_6_53 lower_6_3

theorem upper_8_53 : Upper (oddPrimorial 8) 53 24 :=
  upper_step 7 19 53 24 0
    (by decide) prime_7 upper_7_53 lower_7_2

theorem upper_9_53 : Upper (oddPrimorial 9) 53 24 :=
  upper_step 8 23 53 24 0
    (by decide) prime_8 upper_8_53 lower_8_2

theorem upper_10_53 : Upper (oddPrimorial 10) 53 24 :=
  upper_step 9 29 53 24 0
    (by decide) prime_9 upper_9_53 lower_9_1

theorem upper_11_53 : Upper (oddPrimorial 11) 53 24 :=
  upper_step 10 31 53 24 0
    (by decide) prime_10 upper_10_53 lower_10_1

theorem upper_12_53 : Upper (oddPrimorial 12) 53 24 :=
  upper_step 11 37 53 24 0
    (by decide) prime_11 upper_11_53 lower_11_1

theorem upper_13_53 : Upper (oddPrimorial 13) 53 24 :=
  upper_step 12 41 53 24 0
    (by decide) prime_12 upper_12_53 lower_12_1

theorem upper_14_53 : Upper (oddPrimorial 14) 53 24 :=
  upper_step 13 43 53 24 0
    (by decide) prime_13 upper_13_53 lower_13_1

theorem upper_15_53 : Upper (oddPrimorial 15) 53 24 :=
  upper_step 14 47 53 24 0
    (by decide) prime_14 upper_14_53 lower_14_1

theorem upper_16_53 : Upper (oddPrimorial 16) 53 24 :=
  upper_step 15 53 53 24 0
    (by decide) prime_15 upper_15_53 lower_15_1

theorem upper_51_53 : Upper (oddPrimorial 51) 53 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 51 by decide)) upper_16_53

theorem lower_52_12492 : Lower (oddPrimorial 52) 12492 1617 :=
  lower_step 51 239 12492 1641 24
    (by decide) prime_51 lower_51_12492 upper_51_53

theorem upper_6_52 : Upper (oddPrimorial 6) 52 24 :=
  upper_base 52 24 wheel_upper_52

theorem upper_7_52 : Upper (oddPrimorial 7) 52 24 :=
  upper_step 6 17 52 24 0
    (by decide) prime_6 upper_6_52 lower_6_3

theorem upper_8_52 : Upper (oddPrimorial 8) 52 24 :=
  upper_step 7 19 52 24 0
    (by decide) prime_7 upper_7_52 lower_7_2

theorem upper_9_52 : Upper (oddPrimorial 9) 52 24 :=
  upper_step 8 23 52 24 0
    (by decide) prime_8 upper_8_52 lower_8_2

theorem upper_10_52 : Upper (oddPrimorial 10) 52 24 :=
  upper_step 9 29 52 24 0
    (by decide) prime_9 upper_9_52 lower_9_1

theorem upper_11_52 : Upper (oddPrimorial 11) 52 24 :=
  upper_step 10 31 52 24 0
    (by decide) prime_10 upper_10_52 lower_10_1

theorem upper_12_52 : Upper (oddPrimorial 12) 52 24 :=
  upper_step 11 37 52 24 0
    (by decide) prime_11 upper_11_52 lower_11_1

theorem upper_13_52 : Upper (oddPrimorial 13) 52 24 :=
  upper_step 12 41 52 24 0
    (by decide) prime_12 upper_12_52 lower_12_1

theorem upper_14_52 : Upper (oddPrimorial 14) 52 24 :=
  upper_step 13 43 52 24 0
    (by decide) prime_13 upper_13_52 lower_13_1

theorem upper_15_52 : Upper (oddPrimorial 15) 52 24 :=
  upper_step 14 47 52 24 0
    (by decide) prime_14 upper_14_52 lower_14_1

theorem upper_52_52 : Upper (oddPrimorial 52) 52 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 52 by decide)) upper_15_52

theorem lower_53_12492 : Lower (oddPrimorial 53) 12492 1593 :=
  lower_step 52 241 12492 1617 24
    (by decide) prime_52 lower_52_12492 upper_52_52

theorem upper_6_50 : Upper (oddPrimorial 6) 50 24 :=
  upper_base 50 24 wheel_upper_50

theorem lower_6_2 : Lower (oddPrimorial 6) 2 0 :=
  lower_trivial _ _

theorem upper_7_50 : Upper (oddPrimorial 7) 50 24 :=
  upper_step 6 17 50 24 0
    (by decide) prime_6 upper_6_50 lower_6_2

theorem upper_8_50 : Upper (oddPrimorial 8) 50 24 :=
  upper_step 7 19 50 24 0
    (by decide) prime_7 upper_7_50 lower_7_2

theorem upper_9_50 : Upper (oddPrimorial 9) 50 24 :=
  upper_step 8 23 50 24 0
    (by decide) prime_8 upper_8_50 lower_8_2

theorem upper_10_50 : Upper (oddPrimorial 10) 50 24 :=
  upper_step 9 29 50 24 0
    (by decide) prime_9 upper_9_50 lower_9_1

theorem upper_11_50 : Upper (oddPrimorial 11) 50 24 :=
  upper_step 10 31 50 24 0
    (by decide) prime_10 upper_10_50 lower_10_1

theorem upper_12_50 : Upper (oddPrimorial 12) 50 24 :=
  upper_step 11 37 50 24 0
    (by decide) prime_11 upper_11_50 lower_11_1

theorem upper_13_50 : Upper (oddPrimorial 13) 50 24 :=
  upper_step 12 41 50 24 0
    (by decide) prime_12 upper_12_50 lower_12_1

theorem upper_14_50 : Upper (oddPrimorial 14) 50 24 :=
  upper_step 13 43 50 24 0
    (by decide) prime_13 upper_13_50 lower_13_1

theorem upper_15_50 : Upper (oddPrimorial 15) 50 24 :=
  upper_step 14 47 50 24 0
    (by decide) prime_14 upper_14_50 lower_14_1

theorem upper_53_50 : Upper (oddPrimorial 53) 50 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 53 by decide)) upper_15_50

theorem lower_54_12492 : Lower (oddPrimorial 54) 12492 1569 :=
  lower_step 53 251 12492 1593 24
    (by decide) prime_53 lower_53_12492 upper_53_50

theorem upper_6_49 : Upper (oddPrimorial 6) 49 24 :=
  upper_base 49 24 wheel_upper_49

theorem upper_7_49 : Upper (oddPrimorial 7) 49 24 :=
  upper_step 6 17 49 24 0
    (by decide) prime_6 upper_6_49 lower_6_2

theorem upper_8_49 : Upper (oddPrimorial 8) 49 24 :=
  upper_step 7 19 49 24 0
    (by decide) prime_7 upper_7_49 lower_7_2

theorem upper_9_49 : Upper (oddPrimorial 9) 49 24 :=
  upper_step 8 23 49 24 0
    (by decide) prime_8 upper_8_49 lower_8_2

theorem upper_10_49 : Upper (oddPrimorial 10) 49 24 :=
  upper_step 9 29 49 24 0
    (by decide) prime_9 upper_9_49 lower_9_1

theorem upper_11_49 : Upper (oddPrimorial 11) 49 24 :=
  upper_step 10 31 49 24 0
    (by decide) prime_10 upper_10_49 lower_10_1

theorem upper_12_49 : Upper (oddPrimorial 12) 49 24 :=
  upper_step 11 37 49 24 0
    (by decide) prime_11 upper_11_49 lower_11_1

theorem upper_13_49 : Upper (oddPrimorial 13) 49 24 :=
  upper_step 12 41 49 24 0
    (by decide) prime_12 upper_12_49 lower_12_1

theorem upper_14_49 : Upper (oddPrimorial 14) 49 24 :=
  upper_step 13 43 49 24 0
    (by decide) prime_13 upper_13_49 lower_13_1

theorem upper_15_49 : Upper (oddPrimorial 15) 49 24 :=
  upper_step 14 47 49 24 0
    (by decide) prime_14 upper_14_49 lower_14_1

theorem upper_54_49 : Upper (oddPrimorial 54) 49 24 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 54 by decide)) upper_15_49

theorem lower_55_12492 : Lower (oddPrimorial 55) 12492 1545 :=
  lower_step 54 257 12492 1569 24
    (by decide) prime_54 lower_54_12492 upper_54_49

theorem upper_6_48 : Upper (oddPrimorial 6) 48 23 :=
  upper_base 48 23 wheel_upper_48

theorem upper_7_48 : Upper (oddPrimorial 7) 48 23 :=
  upper_step 6 17 48 23 0
    (by decide) prime_6 upper_6_48 lower_6_2

theorem upper_8_48 : Upper (oddPrimorial 8) 48 23 :=
  upper_step 7 19 48 23 0
    (by decide) prime_7 upper_7_48 lower_7_2

theorem upper_9_48 : Upper (oddPrimorial 9) 48 23 :=
  upper_step 8 23 48 23 0
    (by decide) prime_8 upper_8_48 lower_8_2

theorem upper_10_48 : Upper (oddPrimorial 10) 48 23 :=
  upper_step 9 29 48 23 0
    (by decide) prime_9 upper_9_48 lower_9_1

theorem upper_11_48 : Upper (oddPrimorial 11) 48 23 :=
  upper_step 10 31 48 23 0
    (by decide) prime_10 upper_10_48 lower_10_1

theorem upper_12_48 : Upper (oddPrimorial 12) 48 23 :=
  upper_step 11 37 48 23 0
    (by decide) prime_11 upper_11_48 lower_11_1

theorem upper_13_48 : Upper (oddPrimorial 13) 48 23 :=
  upper_step 12 41 48 23 0
    (by decide) prime_12 upper_12_48 lower_12_1

theorem upper_14_48 : Upper (oddPrimorial 14) 48 23 :=
  upper_step 13 43 48 23 0
    (by decide) prime_13 upper_13_48 lower_13_1

theorem upper_15_48 : Upper (oddPrimorial 15) 48 23 :=
  upper_step 14 47 48 23 0
    (by decide) prime_14 upper_14_48 lower_14_1

theorem upper_55_48 : Upper (oddPrimorial 55) 48 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 55 by decide)) upper_15_48

theorem lower_56_12492 : Lower (oddPrimorial 56) 12492 1522 :=
  lower_step 55 263 12492 1545 23
    (by decide) prime_55 lower_55_12492 upper_55_48

theorem upper_6_47 : Upper (oddPrimorial 6) 47 23 :=
  upper_base 47 23 wheel_upper_47

theorem upper_7_47 : Upper (oddPrimorial 7) 47 23 :=
  upper_step 6 17 47 23 0
    (by decide) prime_6 upper_6_47 lower_6_2

theorem upper_8_47 : Upper (oddPrimorial 8) 47 23 :=
  upper_step 7 19 47 23 0
    (by decide) prime_7 upper_7_47 lower_7_2

theorem upper_9_47 : Upper (oddPrimorial 9) 47 23 :=
  upper_step 8 23 47 23 0
    (by decide) prime_8 upper_8_47 lower_8_2

theorem upper_10_47 : Upper (oddPrimorial 10) 47 23 :=
  upper_step 9 29 47 23 0
    (by decide) prime_9 upper_9_47 lower_9_1

theorem upper_11_47 : Upper (oddPrimorial 11) 47 23 :=
  upper_step 10 31 47 23 0
    (by decide) prime_10 upper_10_47 lower_10_1

theorem upper_12_47 : Upper (oddPrimorial 12) 47 23 :=
  upper_step 11 37 47 23 0
    (by decide) prime_11 upper_11_47 lower_11_1

theorem upper_13_47 : Upper (oddPrimorial 13) 47 23 :=
  upper_step 12 41 47 23 0
    (by decide) prime_12 upper_12_47 lower_12_1

theorem upper_14_47 : Upper (oddPrimorial 14) 47 23 :=
  upper_step 13 43 47 23 0
    (by decide) prime_13 upper_13_47 lower_13_1

theorem upper_15_47 : Upper (oddPrimorial 15) 47 23 :=
  upper_step 14 47 47 23 0
    (by decide) prime_14 upper_14_47 lower_14_1

theorem upper_56_47 : Upper (oddPrimorial 56) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 56 by decide)) upper_15_47

theorem lower_57_12492 : Lower (oddPrimorial 57) 12492 1499 :=
  lower_step 56 269 12492 1522 23
    (by decide) prime_56 lower_56_12492 upper_56_47

theorem upper_57_47 : Upper (oddPrimorial 57) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 57 by decide)) upper_15_47

theorem lower_58_12492 : Lower (oddPrimorial 58) 12492 1476 :=
  lower_step 57 271 12492 1499 23
    (by decide) prime_57 lower_57_12492 upper_57_47

theorem upper_6_46 : Upper (oddPrimorial 6) 46 22 :=
  upper_base 46 22 wheel_upper_46

theorem upper_7_46 : Upper (oddPrimorial 7) 46 22 :=
  upper_step 6 17 46 22 0
    (by decide) prime_6 upper_6_46 lower_6_2

theorem upper_8_46 : Upper (oddPrimorial 8) 46 22 :=
  upper_step 7 19 46 22 0
    (by decide) prime_7 upper_7_46 lower_7_2

theorem upper_9_46 : Upper (oddPrimorial 9) 46 22 :=
  upper_step 8 23 46 22 0
    (by decide) prime_8 upper_8_46 lower_8_2

theorem upper_10_46 : Upper (oddPrimorial 10) 46 22 :=
  upper_step 9 29 46 22 0
    (by decide) prime_9 upper_9_46 lower_9_1

theorem upper_11_46 : Upper (oddPrimorial 11) 46 22 :=
  upper_step 10 31 46 22 0
    (by decide) prime_10 upper_10_46 lower_10_1

theorem upper_12_46 : Upper (oddPrimorial 12) 46 22 :=
  upper_step 11 37 46 22 0
    (by decide) prime_11 upper_11_46 lower_11_1

theorem upper_13_46 : Upper (oddPrimorial 13) 46 22 :=
  upper_step 12 41 46 22 0
    (by decide) prime_12 upper_12_46 lower_12_1

theorem upper_14_46 : Upper (oddPrimorial 14) 46 22 :=
  upper_step 13 43 46 22 0
    (by decide) prime_13 upper_13_46 lower_13_1

theorem upper_58_46 : Upper (oddPrimorial 58) 46 22 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 58 by decide)) upper_14_46

theorem lower_59_12492 : Lower (oddPrimorial 59) 12492 1454 :=
  lower_step 58 277 12492 1476 22
    (by decide) prime_58 lower_58_12492 upper_58_46

theorem upper_6_45 : Upper (oddPrimorial 6) 45 21 :=
  upper_base 45 21 wheel_upper_45

theorem upper_7_45 : Upper (oddPrimorial 7) 45 21 :=
  upper_step 6 17 45 21 0
    (by decide) prime_6 upper_6_45 lower_6_2

theorem upper_8_45 : Upper (oddPrimorial 8) 45 21 :=
  upper_step 7 19 45 21 0
    (by decide) prime_7 upper_7_45 lower_7_2

theorem lower_8_1 : Lower (oddPrimorial 8) 1 0 :=
  lower_trivial _ _

theorem upper_9_45 : Upper (oddPrimorial 9) 45 21 :=
  upper_step 8 23 45 21 0
    (by decide) prime_8 upper_8_45 lower_8_1

theorem upper_10_45 : Upper (oddPrimorial 10) 45 21 :=
  upper_step 9 29 45 21 0
    (by decide) prime_9 upper_9_45 lower_9_1

theorem upper_11_45 : Upper (oddPrimorial 11) 45 21 :=
  upper_step 10 31 45 21 0
    (by decide) prime_10 upper_10_45 lower_10_1

theorem upper_12_45 : Upper (oddPrimorial 12) 45 21 :=
  upper_step 11 37 45 21 0
    (by decide) prime_11 upper_11_45 lower_11_1

theorem upper_13_45 : Upper (oddPrimorial 13) 45 21 :=
  upper_step 12 41 45 21 0
    (by decide) prime_12 upper_12_45 lower_12_1

theorem upper_14_45 : Upper (oddPrimorial 14) 45 21 :=
  upper_step 13 43 45 21 0
    (by decide) prime_13 upper_13_45 lower_13_1

theorem upper_59_45 : Upper (oddPrimorial 59) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 59 by decide)) upper_14_45

theorem lower_60_12492 : Lower (oddPrimorial 60) 12492 1433 :=
  lower_step 59 281 12492 1454 21
    (by decide) prime_59 lower_59_12492 upper_59_45

theorem upper_60_45 : Upper (oddPrimorial 60) 45 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 60 by decide)) upper_14_45

theorem lower_61_12492 : Lower (oddPrimorial 61) 12492 1412 :=
  lower_step 60 283 12492 1433 21
    (by decide) prime_60 lower_60_12492 upper_60_45

theorem upper_6_43 : Upper (oddPrimorial 6) 43 21 :=
  upper_base 43 21 wheel_upper_43

theorem upper_7_43 : Upper (oddPrimorial 7) 43 21 :=
  upper_step 6 17 43 21 0
    (by decide) prime_6 upper_6_43 lower_6_2

theorem upper_8_43 : Upper (oddPrimorial 8) 43 21 :=
  upper_step 7 19 43 21 0
    (by decide) prime_7 upper_7_43 lower_7_2

theorem upper_9_43 : Upper (oddPrimorial 9) 43 21 :=
  upper_step 8 23 43 21 0
    (by decide) prime_8 upper_8_43 lower_8_1

theorem upper_10_43 : Upper (oddPrimorial 10) 43 21 :=
  upper_step 9 29 43 21 0
    (by decide) prime_9 upper_9_43 lower_9_1

theorem upper_11_43 : Upper (oddPrimorial 11) 43 21 :=
  upper_step 10 31 43 21 0
    (by decide) prime_10 upper_10_43 lower_10_1

theorem upper_12_43 : Upper (oddPrimorial 12) 43 21 :=
  upper_step 11 37 43 21 0
    (by decide) prime_11 upper_11_43 lower_11_1

theorem upper_13_43 : Upper (oddPrimorial 13) 43 21 :=
  upper_step 12 41 43 21 0
    (by decide) prime_12 upper_12_43 lower_12_1

theorem upper_14_43 : Upper (oddPrimorial 14) 43 21 :=
  upper_step 13 43 43 21 0
    (by decide) prime_13 upper_13_43 lower_13_1

theorem upper_61_43 : Upper (oddPrimorial 61) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (show 14 ≤ 61 by decide)) upper_14_43

theorem lower_62_12492 : Lower (oddPrimorial 62) 12492 1391 :=
  lower_step 61 293 12492 1412 21
    (by decide) prime_61 lower_61_12492 upper_61_43

theorem upper_6_41 : Upper (oddPrimorial 6) 41 20 :=
  upper_base 41 20 wheel_upper_41

theorem upper_7_41 : Upper (oddPrimorial 7) 41 20 :=
  upper_step 6 17 41 20 0
    (by decide) prime_6 upper_6_41 lower_6_2

theorem upper_8_41 : Upper (oddPrimorial 8) 41 20 :=
  upper_step 7 19 41 20 0
    (by decide) prime_7 upper_7_41 lower_7_2

theorem upper_9_41 : Upper (oddPrimorial 9) 41 20 :=
  upper_step 8 23 41 20 0
    (by decide) prime_8 upper_8_41 lower_8_1

theorem upper_10_41 : Upper (oddPrimorial 10) 41 20 :=
  upper_step 9 29 41 20 0
    (by decide) prime_9 upper_9_41 lower_9_1

theorem upper_11_41 : Upper (oddPrimorial 11) 41 20 :=
  upper_step 10 31 41 20 0
    (by decide) prime_10 upper_10_41 lower_10_1

theorem upper_12_41 : Upper (oddPrimorial 12) 41 20 :=
  upper_step 11 37 41 20 0
    (by decide) prime_11 upper_11_41 lower_11_1

theorem upper_13_41 : Upper (oddPrimorial 13) 41 20 :=
  upper_step 12 41 41 20 0
    (by decide) prime_12 upper_12_41 lower_12_1

theorem upper_62_41 : Upper (oddPrimorial 62) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 62 by decide)) upper_13_41

theorem lower_63_12492 : Lower (oddPrimorial 63) 12492 1371 :=
  lower_step 62 307 12492 1391 20
    (by decide) prime_62 lower_62_12492 upper_62_41

theorem upper_63_41 : Upper (oddPrimorial 63) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (show 13 ≤ 63 by decide)) upper_13_41

theorem lower_64_12492 : Lower (oddPrimorial 64) 12492 1351 :=
  lower_step 63 311 12492 1371 20
    (by decide) prime_63 lower_63_12492 upper_63_41

theorem upper_6_40 : Upper (oddPrimorial 6) 40 19 :=
  upper_base 40 19 wheel_upper_40

theorem upper_7_40 : Upper (oddPrimorial 7) 40 19 :=
  upper_step 6 17 40 19 0
    (by decide) prime_6 upper_6_40 lower_6_2

theorem upper_8_40 : Upper (oddPrimorial 8) 40 19 :=
  upper_step 7 19 40 19 0
    (by decide) prime_7 upper_7_40 lower_7_2

theorem upper_9_40 : Upper (oddPrimorial 9) 40 19 :=
  upper_step 8 23 40 19 0
    (by decide) prime_8 upper_8_40 lower_8_1

theorem upper_10_40 : Upper (oddPrimorial 10) 40 19 :=
  upper_step 9 29 40 19 0
    (by decide) prime_9 upper_9_40 lower_9_1

theorem upper_11_40 : Upper (oddPrimorial 11) 40 19 :=
  upper_step 10 31 40 19 0
    (by decide) prime_10 upper_10_40 lower_10_1

theorem upper_12_40 : Upper (oddPrimorial 12) 40 19 :=
  upper_step 11 37 40 19 0
    (by decide) prime_11 upper_11_40 lower_11_1

theorem upper_64_40 : Upper (oddPrimorial 64) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 64 by decide)) upper_12_40

theorem lower_65_12492 : Lower (oddPrimorial 65) 12492 1332 :=
  lower_step 64 313 12492 1351 19
    (by decide) prime_64 lower_64_12492 upper_64_40

theorem upper_65_40 : Upper (oddPrimorial 65) 40 19 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 65 by decide)) upper_12_40

theorem lower_66_12492 : Lower (oddPrimorial 66) 12492 1313 :=
  lower_step 65 317 12492 1332 19
    (by decide) prime_65 lower_65_12492 upper_65_40

theorem upper_6_38 : Upper (oddPrimorial 6) 38 18 :=
  upper_base 38 18 wheel_upper_38

theorem upper_7_38 : Upper (oddPrimorial 7) 38 18 :=
  upper_step 6 17 38 18 0
    (by decide) prime_6 upper_6_38 lower_6_2

theorem upper_8_38 : Upper (oddPrimorial 8) 38 18 :=
  upper_step 7 19 38 18 0
    (by decide) prime_7 upper_7_38 lower_7_2

theorem upper_9_38 : Upper (oddPrimorial 9) 38 18 :=
  upper_step 8 23 38 18 0
    (by decide) prime_8 upper_8_38 lower_8_1

theorem upper_10_38 : Upper (oddPrimorial 10) 38 18 :=
  upper_step 9 29 38 18 0
    (by decide) prime_9 upper_9_38 lower_9_1

theorem upper_11_38 : Upper (oddPrimorial 11) 38 18 :=
  upper_step 10 31 38 18 0
    (by decide) prime_10 upper_10_38 lower_10_1

theorem upper_12_38 : Upper (oddPrimorial 12) 38 18 :=
  upper_step 11 37 38 18 0
    (by decide) prime_11 upper_11_38 lower_11_1

theorem upper_66_38 : Upper (oddPrimorial 66) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 66 by decide)) upper_12_38

theorem lower_67_12492 : Lower (oddPrimorial 67) 12492 1295 :=
  lower_step 66 331 12492 1313 18
    (by decide) prime_66 lower_66_12492 upper_66_38

theorem upper_67_38 : Upper (oddPrimorial 67) 38 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 12 ≤ 67 by decide)) upper_12_38

theorem lower_68_12492 : Lower (oddPrimorial 68) 12492 1277 :=
  lower_step 67 337 12492 1295 18
    (by decide) prime_67 lower_67_12492 upper_67_38

theorem upper_6_36 : Upper (oddPrimorial 6) 36 18 :=
  upper_base 36 18 wheel_upper_36

theorem upper_7_36 : Upper (oddPrimorial 7) 36 18 :=
  upper_step 6 17 36 18 0
    (by decide) prime_6 upper_6_36 lower_6_2

theorem lower_7_1 : Lower (oddPrimorial 7) 1 0 :=
  lower_trivial _ _

theorem upper_8_36 : Upper (oddPrimorial 8) 36 18 :=
  upper_step 7 19 36 18 0
    (by decide) prime_7 upper_7_36 lower_7_1

theorem upper_9_36 : Upper (oddPrimorial 9) 36 18 :=
  upper_step 8 23 36 18 0
    (by decide) prime_8 upper_8_36 lower_8_1

theorem upper_10_36 : Upper (oddPrimorial 10) 36 18 :=
  upper_step 9 29 36 18 0
    (by decide) prime_9 upper_9_36 lower_9_1

theorem upper_11_36 : Upper (oddPrimorial 11) 36 18 :=
  upper_step 10 31 36 18 0
    (by decide) prime_10 upper_10_36 lower_10_1

theorem upper_68_36 : Upper (oddPrimorial 68) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 68 by decide)) upper_11_36

theorem lower_69_12492 : Lower (oddPrimorial 69) 12492 1259 :=
  lower_step 68 347 12492 1277 18
    (by decide) prime_68 lower_68_12492 upper_68_36

theorem upper_69_36 : Upper (oddPrimorial 69) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 69 by decide)) upper_11_36

theorem lower_70_12492 : Lower (oddPrimorial 70) 12492 1241 :=
  lower_step 69 349 12492 1259 18
    (by decide) prime_69 lower_69_12492 upper_69_36

theorem upper_70_36 : Upper (oddPrimorial 70) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 70 by decide)) upper_11_36

theorem lower_71_12492 : Lower (oddPrimorial 71) 12492 1223 :=
  lower_step 70 353 12492 1241 18
    (by decide) prime_70 lower_70_12492 upper_70_36

theorem upper_6_35 : Upper (oddPrimorial 6) 35 17 :=
  upper_base 35 17 wheel_upper_35

theorem upper_7_35 : Upper (oddPrimorial 7) 35 17 :=
  upper_step 6 17 35 17 0
    (by decide) prime_6 upper_6_35 lower_6_2

theorem upper_8_35 : Upper (oddPrimorial 8) 35 17 :=
  upper_step 7 19 35 17 0
    (by decide) prime_7 upper_7_35 lower_7_1

theorem upper_9_35 : Upper (oddPrimorial 9) 35 17 :=
  upper_step 8 23 35 17 0
    (by decide) prime_8 upper_8_35 lower_8_1

theorem upper_10_35 : Upper (oddPrimorial 10) 35 17 :=
  upper_step 9 29 35 17 0
    (by decide) prime_9 upper_9_35 lower_9_1

theorem upper_11_35 : Upper (oddPrimorial 11) 35 17 :=
  upper_step 10 31 35 17 0
    (by decide) prime_10 upper_10_35 lower_10_1

theorem upper_71_35 : Upper (oddPrimorial 71) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 71 by decide)) upper_11_35

theorem lower_72_12492 : Lower (oddPrimorial 72) 12492 1206 :=
  lower_step 71 359 12492 1223 17
    (by decide) prime_71 lower_71_12492 upper_71_35

theorem upper_72_35 : Upper (oddPrimorial 72) 35 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 72 by decide)) upper_11_35

theorem lower_73_12492 : Lower (oddPrimorial 73) 12492 1189 :=
  lower_step 72 367 12492 1206 17
    (by decide) prime_72 lower_72_12492 upper_72_35

theorem upper_6_34 : Upper (oddPrimorial 6) 34 17 :=
  upper_base 34 17 wheel_upper_34

theorem upper_7_34 : Upper (oddPrimorial 7) 34 17 :=
  upper_step 6 17 34 17 0
    (by decide) prime_6 upper_6_34 lower_6_2

theorem upper_8_34 : Upper (oddPrimorial 8) 34 17 :=
  upper_step 7 19 34 17 0
    (by decide) prime_7 upper_7_34 lower_7_1

theorem upper_9_34 : Upper (oddPrimorial 9) 34 17 :=
  upper_step 8 23 34 17 0
    (by decide) prime_8 upper_8_34 lower_8_1

theorem upper_10_34 : Upper (oddPrimorial 10) 34 17 :=
  upper_step 9 29 34 17 0
    (by decide) prime_9 upper_9_34 lower_9_1

theorem upper_11_34 : Upper (oddPrimorial 11) 34 17 :=
  upper_step 10 31 34 17 0
    (by decide) prime_10 upper_10_34 lower_10_1

theorem upper_73_34 : Upper (oddPrimorial 73) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 73 by decide)) upper_11_34

theorem lower_74_12492 : Lower (oddPrimorial 74) 12492 1172 :=
  lower_step 73 373 12492 1189 17
    (by decide) prime_73 lower_73_12492 upper_73_34

theorem upper_6_33 : Upper (oddPrimorial 6) 33 16 :=
  upper_base 33 16 wheel_upper_33

theorem lower_6_1 : Lower (oddPrimorial 6) 1 0 :=
  lower_trivial _ _

theorem upper_7_33 : Upper (oddPrimorial 7) 33 16 :=
  upper_step 6 17 33 16 0
    (by decide) prime_6 upper_6_33 lower_6_1

theorem upper_8_33 : Upper (oddPrimorial 8) 33 16 :=
  upper_step 7 19 33 16 0
    (by decide) prime_7 upper_7_33 lower_7_1

theorem upper_9_33 : Upper (oddPrimorial 9) 33 16 :=
  upper_step 8 23 33 16 0
    (by decide) prime_8 upper_8_33 lower_8_1

theorem upper_10_33 : Upper (oddPrimorial 10) 33 16 :=
  upper_step 9 29 33 16 0
    (by decide) prime_9 upper_9_33 lower_9_1

theorem upper_11_33 : Upper (oddPrimorial 11) 33 16 :=
  upper_step 10 31 33 16 0
    (by decide) prime_10 upper_10_33 lower_10_1

theorem upper_74_33 : Upper (oddPrimorial 74) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 74 by decide)) upper_11_33

theorem lower_75_12492 : Lower (oddPrimorial 75) 12492 1156 :=
  lower_step 74 379 12492 1172 16
    (by decide) prime_74 lower_74_12492 upper_74_33

theorem upper_75_33 : Upper (oddPrimorial 75) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 75 by decide)) upper_11_33

theorem lower_76_12492 : Lower (oddPrimorial 76) 12492 1140 :=
  lower_step 75 383 12492 1156 16
    (by decide) prime_75 lower_75_12492 upper_75_33

theorem upper_76_33 : Upper (oddPrimorial 76) 33 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 76 by decide)) upper_11_33

theorem lower_77_12492 : Lower (oddPrimorial 77) 12492 1124 :=
  lower_step 76 389 12492 1140 16
    (by decide) prime_76 lower_76_12492 upper_76_33

theorem upper_6_32 : Upper (oddPrimorial 6) 32 16 :=
  upper_base 32 16 wheel_upper_32

theorem upper_7_32 : Upper (oddPrimorial 7) 32 16 :=
  upper_step 6 17 32 16 0
    (by decide) prime_6 upper_6_32 lower_6_1

theorem upper_8_32 : Upper (oddPrimorial 8) 32 16 :=
  upper_step 7 19 32 16 0
    (by decide) prime_7 upper_7_32 lower_7_1

theorem upper_9_32 : Upper (oddPrimorial 9) 32 16 :=
  upper_step 8 23 32 16 0
    (by decide) prime_8 upper_8_32 lower_8_1

theorem upper_10_32 : Upper (oddPrimorial 10) 32 16 :=
  upper_step 9 29 32 16 0
    (by decide) prime_9 upper_9_32 lower_9_1

theorem upper_11_32 : Upper (oddPrimorial 11) 32 16 :=
  upper_step 10 31 32 16 0
    (by decide) prime_10 upper_10_32 lower_10_1

theorem upper_77_32 : Upper (oddPrimorial 77) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 77 by decide)) upper_11_32

theorem lower_78_12492 : Lower (oddPrimorial 78) 12492 1108 :=
  lower_step 77 397 12492 1124 16
    (by decide) prime_77 lower_77_12492 upper_77_32

theorem upper_78_32 : Upper (oddPrimorial 78) 32 16 :=
  upper_divisor_mono (oddPrimorial_dvd (show 11 ≤ 78 by decide)) upper_11_32

theorem lower_79_12492 : Lower (oddPrimorial 79) 12492 1092 :=
  lower_step 78 401 12492 1108 16
    (by decide) prime_78 lower_78_12492 upper_78_32

theorem upper_6_31 : Upper (oddPrimorial 6) 31 16 :=
  upper_base 31 16 wheel_upper_31

theorem upper_7_31 : Upper (oddPrimorial 7) 31 16 :=
  upper_step 6 17 31 16 0
    (by decide) prime_6 upper_6_31 lower_6_1

end JacobsthalH188
