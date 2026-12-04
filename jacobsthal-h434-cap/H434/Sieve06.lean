import H434.Sieve05


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_18_382 : Upper (oddPrimorial 18) 382 145 :=
  upper_step 17 61 382 145 0
    (by decide) prime_17 upper_17_382 lower_17_6

theorem upper_19_382 : Upper (oddPrimorial 19) 382 145 :=
  upper_step 18 67 382 145 0
    (by decide) prime_18 upper_18_382 lower_18_5

theorem upper_20_382 : Upper (oddPrimorial 20) 382 145 :=
  upper_step 19 71 382 145 0
    (by decide) prime_19 upper_19_382 lower_19_5

theorem upper_21_382 : Upper (oddPrimorial 21) 382 145 :=
  upper_step 20 73 382 145 0
    (by decide) prime_20 upper_20_382 lower_20_5

theorem upper_22_382 : Upper (oddPrimorial 22) 382 145 :=
  upper_step 21 79 382 145 0
    (by decide) prime_21 upper_21_382 lower_21_4

theorem upper_23_382 : Upper (oddPrimorial 23) 382 145 :=
  upper_step 22 83 382 145 0
    (by decide) prime_22 upper_22_382 lower_22_4

theorem upper_24_382 : Upper (oddPrimorial 24) 382 145 :=
  upper_step 23 89 382 145 0
    (by decide) prime_23 upper_23_382 lower_23_4

theorem lower_24_3 : Lower (oddPrimorial 24) 3 0 :=
  lower_trivial _ _

theorem upper_25_382 : Upper (oddPrimorial 25) 382 145 :=
  upper_step 24 97 382 145 0
    (by decide) prime_24 upper_24_382 lower_24_3

theorem upper_26_382 : Upper (oddPrimorial 26) 382 145 :=
  upper_step 25 101 382 145 0
    (by decide) prime_25 upper_25_382 lower_25_3

theorem upper_27_382 : Upper (oddPrimorial 27) 382 145 :=
  upper_step 26 103 382 145 0
    (by decide) prime_26 upper_26_382 lower_26_3

theorem upper_28_382 : Upper (oddPrimorial 28) 382 145 :=
  upper_step 27 107 382 145 0
    (by decide) prime_27 upper_27_382 lower_27_3

theorem upper_29_382 : Upper (oddPrimorial 29) 382 145 :=
  upper_step 28 109 382 145 0
    (by decide) prime_28 upper_28_382 lower_28_3

theorem upper_30_382 : Upper (oddPrimorial 30) 382 145 :=
  upper_step 29 113 382 145 0
    (by decide) prime_29 upper_29_382 lower_29_3

theorem upper_31_382 : Upper (oddPrimorial 31) 382 145 :=
  upper_step 30 127 382 145 0
    (by decide) prime_30 upper_30_382 lower_30_3

theorem upper_32_382 : Upper (oddPrimorial 32) 382 145 :=
  upper_step 31 131 382 145 0
    (by decide) prime_31 upper_31_382 lower_31_2

theorem upper_33_382 : Upper (oddPrimorial 33) 382 145 :=
  upper_step 32 137 382 145 0
    (by decide) prime_32 upper_32_382 lower_32_2

theorem upper_34_382 : Upper (oddPrimorial 34) 382 145 :=
  upper_step 33 139 382 145 0
    (by decide) prime_33 upper_33_382 lower_33_2

theorem upper_35_382 : Upper (oddPrimorial 35) 382 145 :=
  upper_step 34 149 382 145 0
    (by decide) prime_34 upper_34_382 lower_34_2

theorem upper_36_382 : Upper (oddPrimorial 36) 382 145 :=
  upper_step 35 151 382 145 0
    (by decide) prime_35 upper_35_382 lower_35_2

theorem upper_37_382 : Upper (oddPrimorial 37) 382 145 :=
  upper_step 36 157 382 145 0
    (by decide) prime_36 upper_36_382 lower_36_2

theorem upper_38_382 : Upper (oddPrimorial 38) 382 145 :=
  upper_step 37 163 382 145 0
    (by decide) prime_37 upper_37_382 lower_37_2

theorem upper_39_382 : Upper (oddPrimorial 39) 382 145 :=
  upper_step 38 167 382 145 0
    (by decide) prime_38 upper_38_382 lower_38_2

theorem upper_40_382 : Upper (oddPrimorial 40) 382 145 :=
  upper_step 39 173 382 145 0
    (by decide) prime_39 upper_39_382 lower_39_2

theorem upper_41_382 : Upper (oddPrimorial 41) 382 145 :=
  upper_step 40 179 382 145 0
    (by decide) prime_40 upper_40_382 lower_40_2

theorem upper_42_382 : Upper (oddPrimorial 42) 382 145 :=
  upper_step 41 181 382 145 0
    (by decide) prime_41 upper_41_382 lower_41_2

theorem upper_43_382 : Upper (oddPrimorial 43) 382 145 :=
  upper_step 42 191 382 145 0
    (by decide) prime_42 upper_42_382 lower_42_2

theorem lower_43_1 : Lower (oddPrimorial 43) 1 0 :=
  lower_trivial _ _

theorem upper_44_382 : Upper (oddPrimorial 44) 382 145 :=
  upper_step 43 193 382 145 0
    (by decide) prime_43 upper_43_382 lower_43_1

theorem upper_45_382 : Upper (oddPrimorial 45) 382 145 :=
  upper_step 44 197 382 145 0
    (by decide) prime_44 upper_44_382 lower_44_1

theorem upper_46_382 : Upper (oddPrimorial 46) 382 145 :=
  upper_step 45 199 382 145 0
    (by decide) prime_45 upper_45_382 lower_45_1

theorem upper_47_382 : Upper (oddPrimorial 47) 382 145 :=
  upper_step 46 211 382 145 0
    (by decide) prime_46 upper_46_382 lower_46_1

theorem lower_47_1 : Lower (oddPrimorial 47) 1 0 :=
  lower_trivial _ _

theorem upper_48_382 : Upper (oddPrimorial 48) 382 145 :=
  upper_step 47 223 382 145 0
    (by decide) prime_47 upper_47_382 lower_47_1

theorem lower_49_86553 : Lower (oddPrimorial 49) 86553 14445 :=
  lower_step 48 227 86553 14590 145
    (by decide) prime_48 lower_48_86553 upper_48_382

theorem upper_6_378 : Upper (oddPrimorial 6) 378 150 :=
  upper_base 378 150 wheel_upper_378

theorem upper_7_378 : Upper (oddPrimorial 7) 378 145 :=
  upper_step 6 17 378 150 5
    (by decide) prime_6 upper_6_378 lower_6_22

theorem lower_6_19 : Lower (oddPrimorial 6) 19 3 :=
  lower_base 19 3 wheel_lower_19

theorem lower_7_19 : Lower (oddPrimorial 7) 19 1 :=
  lower_step 6 17 19 3 2
    (by decide) prime_6 lower_6_19 upper_6_2

theorem upper_8_378 : Upper (oddPrimorial 8) 378 144 :=
  upper_step 7 19 378 145 1
    (by decide) prime_7 upper_7_378 lower_7_19

theorem upper_9_378 : Upper (oddPrimorial 9) 378 144 :=
  upper_step 8 23 378 144 0
    (by decide) prime_8 upper_8_378 lower_8_16

theorem upper_10_378 : Upper (oddPrimorial 10) 378 144 :=
  upper_step 9 29 378 144 0
    (by decide) prime_9 upper_9_378 lower_9_13

theorem upper_11_378 : Upper (oddPrimorial 11) 378 144 :=
  upper_step 10 31 378 144 0
    (by decide) prime_10 upper_10_378 lower_10_12

theorem upper_12_378 : Upper (oddPrimorial 12) 378 144 :=
  upper_step 11 37 378 144 0
    (by decide) prime_11 upper_11_378 lower_11_10

theorem upper_13_378 : Upper (oddPrimorial 13) 378 144 :=
  upper_step 12 41 378 144 0
    (by decide) prime_12 upper_12_378 lower_12_9

theorem upper_14_378 : Upper (oddPrimorial 14) 378 144 :=
  upper_step 13 43 378 144 0
    (by decide) prime_13 upper_13_378 lower_13_8

theorem upper_15_378 : Upper (oddPrimorial 15) 378 144 :=
  upper_step 14 47 378 144 0
    (by decide) prime_14 upper_14_378 lower_14_8

theorem upper_16_378 : Upper (oddPrimorial 16) 378 144 :=
  upper_step 15 53 378 144 0
    (by decide) prime_15 upper_15_378 lower_15_7

theorem upper_17_378 : Upper (oddPrimorial 17) 378 144 :=
  upper_step 16 59 378 144 0
    (by decide) prime_16 upper_16_378 lower_16_6

theorem upper_18_378 : Upper (oddPrimorial 18) 378 144 :=
  upper_step 17 61 378 144 0
    (by decide) prime_17 upper_17_378 lower_17_6

theorem upper_19_378 : Upper (oddPrimorial 19) 378 144 :=
  upper_step 18 67 378 144 0
    (by decide) prime_18 upper_18_378 lower_18_5

theorem upper_20_378 : Upper (oddPrimorial 20) 378 144 :=
  upper_step 19 71 378 144 0
    (by decide) prime_19 upper_19_378 lower_19_5

theorem upper_21_378 : Upper (oddPrimorial 21) 378 144 :=
  upper_step 20 73 378 144 0
    (by decide) prime_20 upper_20_378 lower_20_5

theorem upper_22_378 : Upper (oddPrimorial 22) 378 144 :=
  upper_step 21 79 378 144 0
    (by decide) prime_21 upper_21_378 lower_21_4

theorem upper_23_378 : Upper (oddPrimorial 23) 378 144 :=
  upper_step 22 83 378 144 0
    (by decide) prime_22 upper_22_378 lower_22_4

theorem upper_24_378 : Upper (oddPrimorial 24) 378 144 :=
  upper_step 23 89 378 144 0
    (by decide) prime_23 upper_23_378 lower_23_4

theorem upper_25_378 : Upper (oddPrimorial 25) 378 144 :=
  upper_step 24 97 378 144 0
    (by decide) prime_24 upper_24_378 lower_24_3

theorem upper_26_378 : Upper (oddPrimorial 26) 378 144 :=
  upper_step 25 101 378 144 0
    (by decide) prime_25 upper_25_378 lower_25_3

theorem upper_27_378 : Upper (oddPrimorial 27) 378 144 :=
  upper_step 26 103 378 144 0
    (by decide) prime_26 upper_26_378 lower_26_3

theorem upper_28_378 : Upper (oddPrimorial 28) 378 144 :=
  upper_step 27 107 378 144 0
    (by decide) prime_27 upper_27_378 lower_27_3

theorem upper_29_378 : Upper (oddPrimorial 29) 378 144 :=
  upper_step 28 109 378 144 0
    (by decide) prime_28 upper_28_378 lower_28_3

theorem upper_30_378 : Upper (oddPrimorial 30) 378 144 :=
  upper_step 29 113 378 144 0
    (by decide) prime_29 upper_29_378 lower_29_3

theorem lower_30_2 : Lower (oddPrimorial 30) 2 0 :=
  lower_trivial _ _

theorem upper_31_378 : Upper (oddPrimorial 31) 378 144 :=
  upper_step 30 127 378 144 0
    (by decide) prime_30 upper_30_378 lower_30_2

theorem upper_32_378 : Upper (oddPrimorial 32) 378 144 :=
  upper_step 31 131 378 144 0
    (by decide) prime_31 upper_31_378 lower_31_2

theorem upper_33_378 : Upper (oddPrimorial 33) 378 144 :=
  upper_step 32 137 378 144 0
    (by decide) prime_32 upper_32_378 lower_32_2

theorem upper_34_378 : Upper (oddPrimorial 34) 378 144 :=
  upper_step 33 139 378 144 0
    (by decide) prime_33 upper_33_378 lower_33_2

theorem upper_35_378 : Upper (oddPrimorial 35) 378 144 :=
  upper_step 34 149 378 144 0
    (by decide) prime_34 upper_34_378 lower_34_2

theorem upper_36_378 : Upper (oddPrimorial 36) 378 144 :=
  upper_step 35 151 378 144 0
    (by decide) prime_35 upper_35_378 lower_35_2

theorem upper_37_378 : Upper (oddPrimorial 37) 378 144 :=
  upper_step 36 157 378 144 0
    (by decide) prime_36 upper_36_378 lower_36_2

theorem upper_38_378 : Upper (oddPrimorial 38) 378 144 :=
  upper_step 37 163 378 144 0
    (by decide) prime_37 upper_37_378 lower_37_2

theorem upper_39_378 : Upper (oddPrimorial 39) 378 144 :=
  upper_step 38 167 378 144 0
    (by decide) prime_38 upper_38_378 lower_38_2

theorem upper_40_378 : Upper (oddPrimorial 40) 378 144 :=
  upper_step 39 173 378 144 0
    (by decide) prime_39 upper_39_378 lower_39_2

theorem upper_41_378 : Upper (oddPrimorial 41) 378 144 :=
  upper_step 40 179 378 144 0
    (by decide) prime_40 upper_40_378 lower_40_2

theorem upper_42_378 : Upper (oddPrimorial 42) 378 144 :=
  upper_step 41 181 378 144 0
    (by decide) prime_41 upper_41_378 lower_41_2

theorem lower_42_1 : Lower (oddPrimorial 42) 1 0 :=
  lower_trivial _ _

theorem upper_43_378 : Upper (oddPrimorial 43) 378 144 :=
  upper_step 42 191 378 144 0
    (by decide) prime_42 upper_42_378 lower_42_1

theorem upper_44_378 : Upper (oddPrimorial 44) 378 144 :=
  upper_step 43 193 378 144 0
    (by decide) prime_43 upper_43_378 lower_43_1

theorem upper_45_378 : Upper (oddPrimorial 45) 378 144 :=
  upper_step 44 197 378 144 0
    (by decide) prime_44 upper_44_378 lower_44_1

theorem upper_46_378 : Upper (oddPrimorial 46) 378 144 :=
  upper_step 45 199 378 144 0
    (by decide) prime_45 upper_45_378 lower_45_1

theorem upper_47_378 : Upper (oddPrimorial 47) 378 144 :=
  upper_step 46 211 378 144 0
    (by decide) prime_46 upper_46_378 lower_46_1

theorem upper_48_378 : Upper (oddPrimorial 48) 378 144 :=
  upper_step 47 223 378 144 0
    (by decide) prime_47 upper_47_378 lower_47_1

theorem lower_48_1 : Lower (oddPrimorial 48) 1 0 :=
  lower_trivial _ _

theorem upper_49_378 : Upper (oddPrimorial 49) 378 144 :=
  upper_step 48 227 378 144 0
    (by decide) prime_48 upper_48_378 lower_48_1

theorem lower_50_86553 : Lower (oddPrimorial 50) 86553 14301 :=
  lower_step 49 229 86553 14445 144
    (by decide) prime_49 lower_49_86553 upper_49_378

theorem upper_6_372 : Upper (oddPrimorial 6) 372 148 :=
  upper_base 372 148 wheel_upper_372

theorem upper_7_372 : Upper (oddPrimorial 7) 372 144 :=
  upper_step 6 17 372 148 4
    (by decide) prime_6 upper_6_372 lower_6_21

theorem upper_8_372 : Upper (oddPrimorial 8) 372 143 :=
  upper_step 7 19 372 144 1
    (by decide) prime_7 upper_7_372 lower_7_19

theorem upper_9_372 : Upper (oddPrimorial 9) 372 143 :=
  upper_step 8 23 372 143 0
    (by decide) prime_8 upper_8_372 lower_8_16

theorem lower_9_12 : Lower (oddPrimorial 9) 12 0 :=
  lower_trivial _ _

theorem upper_10_372 : Upper (oddPrimorial 10) 372 143 :=
  upper_step 9 29 372 143 0
    (by decide) prime_9 upper_9_372 lower_9_12

theorem upper_11_372 : Upper (oddPrimorial 11) 372 143 :=
  upper_step 10 31 372 143 0
    (by decide) prime_10 upper_10_372 lower_10_12

theorem upper_12_372 : Upper (oddPrimorial 12) 372 143 :=
  upper_step 11 37 372 143 0
    (by decide) prime_11 upper_11_372 lower_11_10

theorem upper_13_372 : Upper (oddPrimorial 13) 372 143 :=
  upper_step 12 41 372 143 0
    (by decide) prime_12 upper_12_372 lower_12_9

theorem upper_14_372 : Upper (oddPrimorial 14) 372 143 :=
  upper_step 13 43 372 143 0
    (by decide) prime_13 upper_13_372 lower_13_8

theorem lower_14_7 : Lower (oddPrimorial 14) 7 0 :=
  lower_trivial _ _

theorem upper_15_372 : Upper (oddPrimorial 15) 372 143 :=
  upper_step 14 47 372 143 0
    (by decide) prime_14 upper_14_372 lower_14_7

theorem upper_16_372 : Upper (oddPrimorial 16) 372 143 :=
  upper_step 15 53 372 143 0
    (by decide) prime_15 upper_15_372 lower_15_7

theorem upper_17_372 : Upper (oddPrimorial 17) 372 143 :=
  upper_step 16 59 372 143 0
    (by decide) prime_16 upper_16_372 lower_16_6

theorem upper_18_372 : Upper (oddPrimorial 18) 372 143 :=
  upper_step 17 61 372 143 0
    (by decide) prime_17 upper_17_372 lower_17_6

theorem upper_19_372 : Upper (oddPrimorial 19) 372 143 :=
  upper_step 18 67 372 143 0
    (by decide) prime_18 upper_18_372 lower_18_5

theorem upper_20_372 : Upper (oddPrimorial 20) 372 143 :=
  upper_step 19 71 372 143 0
    (by decide) prime_19 upper_19_372 lower_19_5

theorem upper_21_372 : Upper (oddPrimorial 21) 372 143 :=
  upper_step 20 73 372 143 0
    (by decide) prime_20 upper_20_372 lower_20_5

theorem upper_22_372 : Upper (oddPrimorial 22) 372 143 :=
  upper_step 21 79 372 143 0
    (by decide) prime_21 upper_21_372 lower_21_4

theorem upper_23_372 : Upper (oddPrimorial 23) 372 143 :=
  upper_step 22 83 372 143 0
    (by decide) prime_22 upper_22_372 lower_22_4

theorem upper_24_372 : Upper (oddPrimorial 24) 372 143 :=
  upper_step 23 89 372 143 0
    (by decide) prime_23 upper_23_372 lower_23_4

theorem upper_25_372 : Upper (oddPrimorial 25) 372 143 :=
  upper_step 24 97 372 143 0
    (by decide) prime_24 upper_24_372 lower_24_3

theorem upper_26_372 : Upper (oddPrimorial 26) 372 143 :=
  upper_step 25 101 372 143 0
    (by decide) prime_25 upper_25_372 lower_25_3

theorem upper_27_372 : Upper (oddPrimorial 27) 372 143 :=
  upper_step 26 103 372 143 0
    (by decide) prime_26 upper_26_372 lower_26_3

theorem upper_28_372 : Upper (oddPrimorial 28) 372 143 :=
  upper_step 27 107 372 143 0
    (by decide) prime_27 upper_27_372 lower_27_3

theorem upper_29_372 : Upper (oddPrimorial 29) 372 143 :=
  upper_step 28 109 372 143 0
    (by decide) prime_28 upper_28_372 lower_28_3

theorem upper_30_372 : Upper (oddPrimorial 30) 372 143 :=
  upper_step 29 113 372 143 0
    (by decide) prime_29 upper_29_372 lower_29_3

theorem upper_31_372 : Upper (oddPrimorial 31) 372 143 :=
  upper_step 30 127 372 143 0
    (by decide) prime_30 upper_30_372 lower_30_2

theorem upper_32_372 : Upper (oddPrimorial 32) 372 143 :=
  upper_step 31 131 372 143 0
    (by decide) prime_31 upper_31_372 lower_31_2

theorem upper_33_372 : Upper (oddPrimorial 33) 372 143 :=
  upper_step 32 137 372 143 0
    (by decide) prime_32 upper_32_372 lower_32_2

theorem upper_34_372 : Upper (oddPrimorial 34) 372 143 :=
  upper_step 33 139 372 143 0
    (by decide) prime_33 upper_33_372 lower_33_2

theorem upper_35_372 : Upper (oddPrimorial 35) 372 143 :=
  upper_step 34 149 372 143 0
    (by decide) prime_34 upper_34_372 lower_34_2

theorem upper_36_372 : Upper (oddPrimorial 36) 372 143 :=
  upper_step 35 151 372 143 0
    (by decide) prime_35 upper_35_372 lower_35_2

theorem upper_37_372 : Upper (oddPrimorial 37) 372 143 :=
  upper_step 36 157 372 143 0
    (by decide) prime_36 upper_36_372 lower_36_2

theorem upper_38_372 : Upper (oddPrimorial 38) 372 143 :=
  upper_step 37 163 372 143 0
    (by decide) prime_37 upper_37_372 lower_37_2

theorem upper_39_372 : Upper (oddPrimorial 39) 372 143 :=
  upper_step 38 167 372 143 0
    (by decide) prime_38 upper_38_372 lower_38_2

theorem upper_40_372 : Upper (oddPrimorial 40) 372 143 :=
  upper_step 39 173 372 143 0
    (by decide) prime_39 upper_39_372 lower_39_2

theorem upper_41_372 : Upper (oddPrimorial 41) 372 143 :=
  upper_step 40 179 372 143 0
    (by decide) prime_40 upper_40_372 lower_40_2

theorem upper_42_372 : Upper (oddPrimorial 42) 372 143 :=
  upper_step 41 181 372 143 0
    (by decide) prime_41 upper_41_372 lower_41_2

theorem upper_43_372 : Upper (oddPrimorial 43) 372 143 :=
  upper_step 42 191 372 143 0
    (by decide) prime_42 upper_42_372 lower_42_1

theorem upper_44_372 : Upper (oddPrimorial 44) 372 143 :=
  upper_step 43 193 372 143 0
    (by decide) prime_43 upper_43_372 lower_43_1

theorem upper_45_372 : Upper (oddPrimorial 45) 372 143 :=
  upper_step 44 197 372 143 0
    (by decide) prime_44 upper_44_372 lower_44_1

theorem upper_46_372 : Upper (oddPrimorial 46) 372 143 :=
  upper_step 45 199 372 143 0
    (by decide) prime_45 upper_45_372 lower_45_1

theorem upper_47_372 : Upper (oddPrimorial 47) 372 143 :=
  upper_step 46 211 372 143 0
    (by decide) prime_46 upper_46_372 lower_46_1

theorem upper_48_372 : Upper (oddPrimorial 48) 372 143 :=
  upper_step 47 223 372 143 0
    (by decide) prime_47 upper_47_372 lower_47_1

theorem upper_49_372 : Upper (oddPrimorial 49) 372 143 :=
  upper_step 48 227 372 143 0
    (by decide) prime_48 upper_48_372 lower_48_1

theorem lower_49_1 : Lower (oddPrimorial 49) 1 0 :=
  lower_trivial _ _

theorem upper_50_372 : Upper (oddPrimorial 50) 372 143 :=
  upper_step 49 229 372 143 0
    (by decide) prime_49 upper_49_372 lower_49_1

theorem lower_51_86553 : Lower (oddPrimorial 51) 86553 14158 :=
  lower_step 50 233 86553 14301 143
    (by decide) prime_50 lower_50_86553 upper_50_372

theorem upper_6_363 : Upper (oddPrimorial 6) 363 145 :=
  upper_base 363 145 wheel_upper_363

theorem upper_7_363 : Upper (oddPrimorial 7) 363 141 :=
  upper_step 6 17 363 145 4
    (by decide) prime_6 upper_6_363 lower_6_21

theorem upper_8_363 : Upper (oddPrimorial 8) 363 140 :=
  upper_step 7 19 363 141 1
    (by decide) prime_7 upper_7_363 lower_7_19

theorem lower_8_15 : Lower (oddPrimorial 8) 15 0 :=
  lower_trivial _ _

theorem upper_9_363 : Upper (oddPrimorial 9) 363 140 :=
  upper_step 8 23 363 140 0
    (by decide) prime_8 upper_8_363 lower_8_15

theorem upper_10_363 : Upper (oddPrimorial 10) 363 140 :=
  upper_step 9 29 363 140 0
    (by decide) prime_9 upper_9_363 lower_9_12

theorem lower_10_11 : Lower (oddPrimorial 10) 11 0 :=
  lower_trivial _ _

theorem upper_11_363 : Upper (oddPrimorial 11) 363 140 :=
  upper_step 10 31 363 140 0
    (by decide) prime_10 upper_10_363 lower_10_11

theorem lower_11_9 : Lower (oddPrimorial 11) 9 0 :=
  lower_trivial _ _

theorem upper_12_363 : Upper (oddPrimorial 12) 363 140 :=
  upper_step 11 37 363 140 0
    (by decide) prime_11 upper_11_363 lower_11_9

theorem lower_12_8 : Lower (oddPrimorial 12) 8 0 :=
  lower_trivial _ _

theorem upper_13_363 : Upper (oddPrimorial 13) 363 140 :=
  upper_step 12 41 363 140 0
    (by decide) prime_12 upper_12_363 lower_12_8

theorem upper_14_363 : Upper (oddPrimorial 14) 363 140 :=
  upper_step 13 43 363 140 0
    (by decide) prime_13 upper_13_363 lower_13_8

theorem upper_15_363 : Upper (oddPrimorial 15) 363 140 :=
  upper_step 14 47 363 140 0
    (by decide) prime_14 upper_14_363 lower_14_7

theorem lower_15_6 : Lower (oddPrimorial 15) 6 0 :=
  lower_trivial _ _

theorem upper_16_363 : Upper (oddPrimorial 16) 363 140 :=
  upper_step 15 53 363 140 0
    (by decide) prime_15 upper_15_363 lower_15_6

theorem upper_17_363 : Upper (oddPrimorial 17) 363 140 :=
  upper_step 16 59 363 140 0
    (by decide) prime_16 upper_16_363 lower_16_6

theorem lower_17_5 : Lower (oddPrimorial 17) 5 0 :=
  lower_trivial _ _

theorem upper_18_363 : Upper (oddPrimorial 18) 363 140 :=
  upper_step 17 61 363 140 0
    (by decide) prime_17 upper_17_363 lower_17_5

theorem upper_19_363 : Upper (oddPrimorial 19) 363 140 :=
  upper_step 18 67 363 140 0
    (by decide) prime_18 upper_18_363 lower_18_5

theorem upper_20_363 : Upper (oddPrimorial 20) 363 140 :=
  upper_step 19 71 363 140 0
    (by decide) prime_19 upper_19_363 lower_19_5

theorem lower_20_4 : Lower (oddPrimorial 20) 4 0 :=
  lower_trivial _ _

theorem upper_21_363 : Upper (oddPrimorial 21) 363 140 :=
  upper_step 20 73 363 140 0
    (by decide) prime_20 upper_20_363 lower_20_4

theorem upper_22_363 : Upper (oddPrimorial 22) 363 140 :=
  upper_step 21 79 363 140 0
    (by decide) prime_21 upper_21_363 lower_21_4

theorem upper_23_363 : Upper (oddPrimorial 23) 363 140 :=
  upper_step 22 83 363 140 0
    (by decide) prime_22 upper_22_363 lower_22_4

theorem upper_24_363 : Upper (oddPrimorial 24) 363 140 :=
  upper_step 23 89 363 140 0
    (by decide) prime_23 upper_23_363 lower_23_4

theorem upper_25_363 : Upper (oddPrimorial 25) 363 140 :=
  upper_step 24 97 363 140 0
    (by decide) prime_24 upper_24_363 lower_24_3

theorem upper_26_363 : Upper (oddPrimorial 26) 363 140 :=
  upper_step 25 101 363 140 0
    (by decide) prime_25 upper_25_363 lower_25_3

theorem upper_27_363 : Upper (oddPrimorial 27) 363 140 :=
  upper_step 26 103 363 140 0
    (by decide) prime_26 upper_26_363 lower_26_3

theorem upper_28_363 : Upper (oddPrimorial 28) 363 140 :=
  upper_step 27 107 363 140 0
    (by decide) prime_27 upper_27_363 lower_27_3

theorem upper_29_363 : Upper (oddPrimorial 29) 363 140 :=
  upper_step 28 109 363 140 0
    (by decide) prime_28 upper_28_363 lower_28_3

theorem upper_30_363 : Upper (oddPrimorial 30) 363 140 :=
  upper_step 29 113 363 140 0
    (by decide) prime_29 upper_29_363 lower_29_3

theorem upper_31_363 : Upper (oddPrimorial 31) 363 140 :=
  upper_step 30 127 363 140 0
    (by decide) prime_30 upper_30_363 lower_30_2

theorem upper_32_363 : Upper (oddPrimorial 32) 363 140 :=
  upper_step 31 131 363 140 0
    (by decide) prime_31 upper_31_363 lower_31_2

theorem upper_33_363 : Upper (oddPrimorial 33) 363 140 :=
  upper_step 32 137 363 140 0
    (by decide) prime_32 upper_32_363 lower_32_2

theorem upper_34_363 : Upper (oddPrimorial 34) 363 140 :=
  upper_step 33 139 363 140 0
    (by decide) prime_33 upper_33_363 lower_33_2

theorem upper_35_363 : Upper (oddPrimorial 35) 363 140 :=
  upper_step 34 149 363 140 0
    (by decide) prime_34 upper_34_363 lower_34_2

theorem upper_36_363 : Upper (oddPrimorial 36) 363 140 :=
  upper_step 35 151 363 140 0
    (by decide) prime_35 upper_35_363 lower_35_2

theorem upper_37_363 : Upper (oddPrimorial 37) 363 140 :=
  upper_step 36 157 363 140 0
    (by decide) prime_36 upper_36_363 lower_36_2

theorem upper_38_363 : Upper (oddPrimorial 38) 363 140 :=
  upper_step 37 163 363 140 0
    (by decide) prime_37 upper_37_363 lower_37_2

theorem upper_39_363 : Upper (oddPrimorial 39) 363 140 :=
  upper_step 38 167 363 140 0
    (by decide) prime_38 upper_38_363 lower_38_2

theorem upper_40_363 : Upper (oddPrimorial 40) 363 140 :=
  upper_step 39 173 363 140 0
    (by decide) prime_39 upper_39_363 lower_39_2

theorem upper_41_363 : Upper (oddPrimorial 41) 363 140 :=
  upper_step 40 179 363 140 0
    (by decide) prime_40 upper_40_363 lower_40_2

theorem upper_42_363 : Upper (oddPrimorial 42) 363 140 :=
  upper_step 41 181 363 140 0
    (by decide) prime_41 upper_41_363 lower_41_2

theorem upper_43_363 : Upper (oddPrimorial 43) 363 140 :=
  upper_step 42 191 363 140 0
    (by decide) prime_42 upper_42_363 lower_42_1

theorem upper_44_363 : Upper (oddPrimorial 44) 363 140 :=
  upper_step 43 193 363 140 0
    (by decide) prime_43 upper_43_363 lower_43_1

theorem upper_45_363 : Upper (oddPrimorial 45) 363 140 :=
  upper_step 44 197 363 140 0
    (by decide) prime_44 upper_44_363 lower_44_1

theorem upper_46_363 : Upper (oddPrimorial 46) 363 140 :=
  upper_step 45 199 363 140 0
    (by decide) prime_45 upper_45_363 lower_45_1

theorem upper_47_363 : Upper (oddPrimorial 47) 363 140 :=
  upper_step 46 211 363 140 0
    (by decide) prime_46 upper_46_363 lower_46_1

theorem upper_48_363 : Upper (oddPrimorial 48) 363 140 :=
  upper_step 47 223 363 140 0
    (by decide) prime_47 upper_47_363 lower_47_1

theorem upper_49_363 : Upper (oddPrimorial 49) 363 140 :=
  upper_step 48 227 363 140 0
    (by decide) prime_48 upper_48_363 lower_48_1

theorem upper_50_363 : Upper (oddPrimorial 50) 363 140 :=
  upper_step 49 229 363 140 0
    (by decide) prime_49 upper_49_363 lower_49_1

theorem lower_50_1 : Lower (oddPrimorial 50) 1 0 :=
  lower_trivial _ _

theorem upper_51_363 : Upper (oddPrimorial 51) 363 140 :=
  upper_step 50 233 363 140 0
    (by decide) prime_50 upper_50_363 lower_50_1

theorem lower_52_86553 : Lower (oddPrimorial 52) 86553 14018 :=
  lower_step 51 239 86553 14158 140
    (by decide) prime_51 lower_51_86553 upper_51_363

theorem upper_6_360 : Upper (oddPrimorial 6) 360 143 :=
  upper_base 360 143 wheel_upper_360

theorem upper_7_360 : Upper (oddPrimorial 7) 360 139 :=
  upper_step 6 17 360 143 4
    (by decide) prime_6 upper_6_360 lower_6_21

theorem lower_6_18 : Lower (oddPrimorial 6) 18 3 :=
  lower_base 18 3 wheel_lower_18

theorem lower_7_18 : Lower (oddPrimorial 7) 18 1 :=
  lower_step 6 17 18 3 2
    (by decide) prime_6 lower_6_18 upper_6_2

theorem upper_8_360 : Upper (oddPrimorial 8) 360 138 :=
  upper_step 7 19 360 139 1
    (by decide) prime_7 upper_7_360 lower_7_18

theorem upper_9_360 : Upper (oddPrimorial 9) 360 138 :=
  upper_step 8 23 360 138 0
    (by decide) prime_8 upper_8_360 lower_8_15

theorem upper_10_360 : Upper (oddPrimorial 10) 360 138 :=
  upper_step 9 29 360 138 0
    (by decide) prime_9 upper_9_360 lower_9_12

theorem upper_11_360 : Upper (oddPrimorial 11) 360 138 :=
  upper_step 10 31 360 138 0
    (by decide) prime_10 upper_10_360 lower_10_11

theorem upper_12_360 : Upper (oddPrimorial 12) 360 138 :=
  upper_step 11 37 360 138 0
    (by decide) prime_11 upper_11_360 lower_11_9

theorem upper_13_360 : Upper (oddPrimorial 13) 360 138 :=
  upper_step 12 41 360 138 0
    (by decide) prime_12 upper_12_360 lower_12_8

theorem upper_14_360 : Upper (oddPrimorial 14) 360 138 :=
  upper_step 13 43 360 138 0
    (by decide) prime_13 upper_13_360 lower_13_8

theorem upper_15_360 : Upper (oddPrimorial 15) 360 138 :=
  upper_step 14 47 360 138 0
    (by decide) prime_14 upper_14_360 lower_14_7

theorem upper_16_360 : Upper (oddPrimorial 16) 360 138 :=
  upper_step 15 53 360 138 0
    (by decide) prime_15 upper_15_360 lower_15_6

theorem upper_17_360 : Upper (oddPrimorial 17) 360 138 :=
  upper_step 16 59 360 138 0
    (by decide) prime_16 upper_16_360 lower_16_6

theorem upper_18_360 : Upper (oddPrimorial 18) 360 138 :=
  upper_step 17 61 360 138 0
    (by decide) prime_17 upper_17_360 lower_17_5

theorem upper_19_360 : Upper (oddPrimorial 19) 360 138 :=
  upper_step 18 67 360 138 0
    (by decide) prime_18 upper_18_360 lower_18_5

theorem upper_20_360 : Upper (oddPrimorial 20) 360 138 :=
  upper_step 19 71 360 138 0
    (by decide) prime_19 upper_19_360 lower_19_5

theorem upper_21_360 : Upper (oddPrimorial 21) 360 138 :=
  upper_step 20 73 360 138 0
    (by decide) prime_20 upper_20_360 lower_20_4

theorem upper_22_360 : Upper (oddPrimorial 22) 360 138 :=
  upper_step 21 79 360 138 0
    (by decide) prime_21 upper_21_360 lower_21_4

theorem upper_23_360 : Upper (oddPrimorial 23) 360 138 :=
  upper_step 22 83 360 138 0
    (by decide) prime_22 upper_22_360 lower_22_4

theorem upper_24_360 : Upper (oddPrimorial 24) 360 138 :=
  upper_step 23 89 360 138 0
    (by decide) prime_23 upper_23_360 lower_23_4

theorem upper_25_360 : Upper (oddPrimorial 25) 360 138 :=
  upper_step 24 97 360 138 0
    (by decide) prime_24 upper_24_360 lower_24_3

theorem upper_26_360 : Upper (oddPrimorial 26) 360 138 :=
  upper_step 25 101 360 138 0
    (by decide) prime_25 upper_25_360 lower_25_3

theorem upper_27_360 : Upper (oddPrimorial 27) 360 138 :=
  upper_step 26 103 360 138 0
    (by decide) prime_26 upper_26_360 lower_26_3

theorem upper_28_360 : Upper (oddPrimorial 28) 360 138 :=
  upper_step 27 107 360 138 0
    (by decide) prime_27 upper_27_360 lower_27_3

theorem upper_29_360 : Upper (oddPrimorial 29) 360 138 :=
  upper_step 28 109 360 138 0
    (by decide) prime_28 upper_28_360 lower_28_3

theorem upper_30_360 : Upper (oddPrimorial 30) 360 138 :=
  upper_step 29 113 360 138 0
    (by decide) prime_29 upper_29_360 lower_29_3

theorem upper_31_360 : Upper (oddPrimorial 31) 360 138 :=
  upper_step 30 127 360 138 0
    (by decide) prime_30 upper_30_360 lower_30_2

theorem upper_32_360 : Upper (oddPrimorial 32) 360 138 :=
  upper_step 31 131 360 138 0
    (by decide) prime_31 upper_31_360 lower_31_2

theorem upper_33_360 : Upper (oddPrimorial 33) 360 138 :=
  upper_step 32 137 360 138 0
    (by decide) prime_32 upper_32_360 lower_32_2

theorem upper_34_360 : Upper (oddPrimorial 34) 360 138 :=
  upper_step 33 139 360 138 0
    (by decide) prime_33 upper_33_360 lower_33_2

theorem upper_35_360 : Upper (oddPrimorial 35) 360 138 :=
  upper_step 34 149 360 138 0
    (by decide) prime_34 upper_34_360 lower_34_2

theorem upper_36_360 : Upper (oddPrimorial 36) 360 138 :=
  upper_step 35 151 360 138 0
    (by decide) prime_35 upper_35_360 lower_35_2

theorem upper_37_360 : Upper (oddPrimorial 37) 360 138 :=
  upper_step 36 157 360 138 0
    (by decide) prime_36 upper_36_360 lower_36_2

theorem upper_38_360 : Upper (oddPrimorial 38) 360 138 :=
  upper_step 37 163 360 138 0
    (by decide) prime_37 upper_37_360 lower_37_2

theorem upper_39_360 : Upper (oddPrimorial 39) 360 138 :=
  upper_step 38 167 360 138 0
    (by decide) prime_38 upper_38_360 lower_38_2

theorem upper_40_360 : Upper (oddPrimorial 40) 360 138 :=
  upper_step 39 173 360 138 0
    (by decide) prime_39 upper_39_360 lower_39_2

theorem upper_41_360 : Upper (oddPrimorial 41) 360 138 :=
  upper_step 40 179 360 138 0
    (by decide) prime_40 upper_40_360 lower_40_2

theorem lower_41_1 : Lower (oddPrimorial 41) 1 0 :=
  lower_trivial _ _

theorem upper_42_360 : Upper (oddPrimorial 42) 360 138 :=
  upper_step 41 181 360 138 0
    (by decide) prime_41 upper_41_360 lower_41_1

theorem upper_43_360 : Upper (oddPrimorial 43) 360 138 :=
  upper_step 42 191 360 138 0
    (by decide) prime_42 upper_42_360 lower_42_1

theorem upper_44_360 : Upper (oddPrimorial 44) 360 138 :=
  upper_step 43 193 360 138 0
    (by decide) prime_43 upper_43_360 lower_43_1

theorem upper_45_360 : Upper (oddPrimorial 45) 360 138 :=
  upper_step 44 197 360 138 0
    (by decide) prime_44 upper_44_360 lower_44_1

theorem upper_46_360 : Upper (oddPrimorial 46) 360 138 :=
  upper_step 45 199 360 138 0
    (by decide) prime_45 upper_45_360 lower_45_1

theorem upper_47_360 : Upper (oddPrimorial 47) 360 138 :=
  upper_step 46 211 360 138 0
    (by decide) prime_46 upper_46_360 lower_46_1

theorem upper_48_360 : Upper (oddPrimorial 48) 360 138 :=
  upper_step 47 223 360 138 0
    (by decide) prime_47 upper_47_360 lower_47_1

theorem upper_49_360 : Upper (oddPrimorial 49) 360 138 :=
  upper_step 48 227 360 138 0
    (by decide) prime_48 upper_48_360 lower_48_1

theorem upper_50_360 : Upper (oddPrimorial 50) 360 138 :=
  upper_step 49 229 360 138 0
    (by decide) prime_49 upper_49_360 lower_49_1

theorem upper_51_360 : Upper (oddPrimorial 51) 360 138 :=
  upper_step 50 233 360 138 0
    (by decide) prime_50 upper_50_360 lower_50_1

theorem lower_51_1 : Lower (oddPrimorial 51) 1 0 :=
  lower_trivial _ _

theorem upper_52_360 : Upper (oddPrimorial 52) 360 138 :=
  upper_step 51 239 360 138 0
    (by decide) prime_51 upper_51_360 lower_51_1

theorem lower_53_86553 : Lower (oddPrimorial 53) 86553 13880 :=
  lower_step 52 241 86553 14018 138
    (by decide) prime_52 lower_52_86553 upper_52_360

theorem upper_6_345 : Upper (oddPrimorial 6) 345 138 :=
  upper_base 345 138 wheel_upper_345

theorem upper_7_345 : Upper (oddPrimorial 7) 345 134 :=
  upper_step 6 17 345 138 4
    (by decide) prime_6 upper_6_345 lower_6_20

theorem upper_8_345 : Upper (oddPrimorial 8) 345 133 :=
  upper_step 7 19 345 134 1
    (by decide) prime_7 upper_7_345 lower_7_18

theorem upper_9_345 : Upper (oddPrimorial 9) 345 133 :=
  upper_step 8 23 345 133 0
    (by decide) prime_8 upper_8_345 lower_8_15

theorem lower_9_11 : Lower (oddPrimorial 9) 11 0 :=
  lower_trivial _ _

theorem upper_10_345 : Upper (oddPrimorial 10) 345 133 :=
  upper_step 9 29 345 133 0
    (by decide) prime_9 upper_9_345 lower_9_11

theorem upper_11_345 : Upper (oddPrimorial 11) 345 133 :=
  upper_step 10 31 345 133 0
    (by decide) prime_10 upper_10_345 lower_10_11

theorem upper_12_345 : Upper (oddPrimorial 12) 345 133 :=
  upper_step 11 37 345 133 0
    (by decide) prime_11 upper_11_345 lower_11_9

theorem upper_13_345 : Upper (oddPrimorial 13) 345 133 :=
  upper_step 12 41 345 133 0
    (by decide) prime_12 upper_12_345 lower_12_8

end JacobsthalH434
