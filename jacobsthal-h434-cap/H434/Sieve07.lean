import H434.Sieve06


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_14_345 : Upper (oddPrimorial 14) 345 133 :=
  upper_step 13 43 345 133 0
    (by decide) prime_13 upper_13_345 lower_13_8

theorem upper_15_345 : Upper (oddPrimorial 15) 345 133 :=
  upper_step 14 47 345 133 0
    (by decide) prime_14 upper_14_345 lower_14_7

theorem upper_16_345 : Upper (oddPrimorial 16) 345 133 :=
  upper_step 15 53 345 133 0
    (by decide) prime_15 upper_15_345 lower_15_6

theorem lower_16_5 : Lower (oddPrimorial 16) 5 0 :=
  lower_trivial _ _

theorem upper_17_345 : Upper (oddPrimorial 17) 345 133 :=
  upper_step 16 59 345 133 0
    (by decide) prime_16 upper_16_345 lower_16_5

theorem upper_18_345 : Upper (oddPrimorial 18) 345 133 :=
  upper_step 17 61 345 133 0
    (by decide) prime_17 upper_17_345 lower_17_5

theorem upper_19_345 : Upper (oddPrimorial 19) 345 133 :=
  upper_step 18 67 345 133 0
    (by decide) prime_18 upper_18_345 lower_18_5

theorem lower_19_4 : Lower (oddPrimorial 19) 4 0 :=
  lower_trivial _ _

theorem upper_20_345 : Upper (oddPrimorial 20) 345 133 :=
  upper_step 19 71 345 133 0
    (by decide) prime_19 upper_19_345 lower_19_4

theorem upper_21_345 : Upper (oddPrimorial 21) 345 133 :=
  upper_step 20 73 345 133 0
    (by decide) prime_20 upper_20_345 lower_20_4

theorem upper_22_345 : Upper (oddPrimorial 22) 345 133 :=
  upper_step 21 79 345 133 0
    (by decide) prime_21 upper_21_345 lower_21_4

theorem upper_23_345 : Upper (oddPrimorial 23) 345 133 :=
  upper_step 22 83 345 133 0
    (by decide) prime_22 upper_22_345 lower_22_4

theorem lower_23_3 : Lower (oddPrimorial 23) 3 0 :=
  lower_trivial _ _

theorem upper_24_345 : Upper (oddPrimorial 24) 345 133 :=
  upper_step 23 89 345 133 0
    (by decide) prime_23 upper_23_345 lower_23_3

theorem upper_25_345 : Upper (oddPrimorial 25) 345 133 :=
  upper_step 24 97 345 133 0
    (by decide) prime_24 upper_24_345 lower_24_3

theorem upper_26_345 : Upper (oddPrimorial 26) 345 133 :=
  upper_step 25 101 345 133 0
    (by decide) prime_25 upper_25_345 lower_25_3

theorem upper_27_345 : Upper (oddPrimorial 27) 345 133 :=
  upper_step 26 103 345 133 0
    (by decide) prime_26 upper_26_345 lower_26_3

theorem upper_28_345 : Upper (oddPrimorial 28) 345 133 :=
  upper_step 27 107 345 133 0
    (by decide) prime_27 upper_27_345 lower_27_3

theorem upper_29_345 : Upper (oddPrimorial 29) 345 133 :=
  upper_step 28 109 345 133 0
    (by decide) prime_28 upper_28_345 lower_28_3

theorem upper_30_345 : Upper (oddPrimorial 30) 345 133 :=
  upper_step 29 113 345 133 0
    (by decide) prime_29 upper_29_345 lower_29_3

theorem upper_31_345 : Upper (oddPrimorial 31) 345 133 :=
  upper_step 30 127 345 133 0
    (by decide) prime_30 upper_30_345 lower_30_2

theorem upper_32_345 : Upper (oddPrimorial 32) 345 133 :=
  upper_step 31 131 345 133 0
    (by decide) prime_31 upper_31_345 lower_31_2

theorem upper_33_345 : Upper (oddPrimorial 33) 345 133 :=
  upper_step 32 137 345 133 0
    (by decide) prime_32 upper_32_345 lower_32_2

theorem upper_34_345 : Upper (oddPrimorial 34) 345 133 :=
  upper_step 33 139 345 133 0
    (by decide) prime_33 upper_33_345 lower_33_2

theorem upper_35_345 : Upper (oddPrimorial 35) 345 133 :=
  upper_step 34 149 345 133 0
    (by decide) prime_34 upper_34_345 lower_34_2

theorem upper_36_345 : Upper (oddPrimorial 36) 345 133 :=
  upper_step 35 151 345 133 0
    (by decide) prime_35 upper_35_345 lower_35_2

theorem upper_37_345 : Upper (oddPrimorial 37) 345 133 :=
  upper_step 36 157 345 133 0
    (by decide) prime_36 upper_36_345 lower_36_2

theorem upper_38_345 : Upper (oddPrimorial 38) 345 133 :=
  upper_step 37 163 345 133 0
    (by decide) prime_37 upper_37_345 lower_37_2

theorem upper_39_345 : Upper (oddPrimorial 39) 345 133 :=
  upper_step 38 167 345 133 0
    (by decide) prime_38 upper_38_345 lower_38_2

theorem lower_39_1 : Lower (oddPrimorial 39) 1 0 :=
  lower_trivial _ _

theorem upper_40_345 : Upper (oddPrimorial 40) 345 133 :=
  upper_step 39 173 345 133 0
    (by decide) prime_39 upper_39_345 lower_39_1

theorem lower_40_1 : Lower (oddPrimorial 40) 1 0 :=
  lower_trivial _ _

theorem upper_41_345 : Upper (oddPrimorial 41) 345 133 :=
  upper_step 40 179 345 133 0
    (by decide) prime_40 upper_40_345 lower_40_1

theorem upper_42_345 : Upper (oddPrimorial 42) 345 133 :=
  upper_step 41 181 345 133 0
    (by decide) prime_41 upper_41_345 lower_41_1

theorem upper_43_345 : Upper (oddPrimorial 43) 345 133 :=
  upper_step 42 191 345 133 0
    (by decide) prime_42 upper_42_345 lower_42_1

theorem upper_44_345 : Upper (oddPrimorial 44) 345 133 :=
  upper_step 43 193 345 133 0
    (by decide) prime_43 upper_43_345 lower_43_1

theorem upper_45_345 : Upper (oddPrimorial 45) 345 133 :=
  upper_step 44 197 345 133 0
    (by decide) prime_44 upper_44_345 lower_44_1

theorem upper_46_345 : Upper (oddPrimorial 46) 345 133 :=
  upper_step 45 199 345 133 0
    (by decide) prime_45 upper_45_345 lower_45_1

theorem upper_47_345 : Upper (oddPrimorial 47) 345 133 :=
  upper_step 46 211 345 133 0
    (by decide) prime_46 upper_46_345 lower_46_1

theorem upper_48_345 : Upper (oddPrimorial 48) 345 133 :=
  upper_step 47 223 345 133 0
    (by decide) prime_47 upper_47_345 lower_47_1

theorem upper_49_345 : Upper (oddPrimorial 49) 345 133 :=
  upper_step 48 227 345 133 0
    (by decide) prime_48 upper_48_345 lower_48_1

theorem upper_50_345 : Upper (oddPrimorial 50) 345 133 :=
  upper_step 49 229 345 133 0
    (by decide) prime_49 upper_49_345 lower_49_1

theorem upper_51_345 : Upper (oddPrimorial 51) 345 133 :=
  upper_step 50 233 345 133 0
    (by decide) prime_50 upper_50_345 lower_50_1

theorem upper_52_345 : Upper (oddPrimorial 52) 345 133 :=
  upper_step 51 239 345 133 0
    (by decide) prime_51 upper_51_345 lower_51_1

theorem lower_52_1 : Lower (oddPrimorial 52) 1 0 :=
  lower_trivial _ _

theorem upper_53_345 : Upper (oddPrimorial 53) 345 133 :=
  upper_step 52 241 345 133 0
    (by decide) prime_52 upper_52_345 lower_52_1

theorem lower_54_86553 : Lower (oddPrimorial 54) 86553 13747 :=
  lower_step 53 251 86553 13880 133
    (by decide) prime_53 lower_53_86553 upper_53_345

theorem upper_6_337 : Upper (oddPrimorial 6) 337 135 :=
  upper_base 337 135 wheel_upper_337

theorem upper_7_337 : Upper (oddPrimorial 7) 337 132 :=
  upper_step 6 17 337 135 3
    (by decide) prime_6 upper_6_337 lower_6_19

theorem lower_6_17 : Lower (oddPrimorial 6) 17 2 :=
  lower_base 17 2 wheel_lower_17

theorem upper_6_1 : Upper (oddPrimorial 6) 1 1 :=
  upper_trivial _ _

theorem lower_7_17 : Lower (oddPrimorial 7) 17 1 :=
  lower_step 6 17 17 2 1
    (by decide) prime_6 lower_6_17 upper_6_1

theorem upper_8_337 : Upper (oddPrimorial 8) 337 131 :=
  upper_step 7 19 337 132 1
    (by decide) prime_7 upper_7_337 lower_7_17

theorem lower_8_14 : Lower (oddPrimorial 8) 14 0 :=
  lower_trivial _ _

theorem upper_9_337 : Upper (oddPrimorial 9) 337 131 :=
  upper_step 8 23 337 131 0
    (by decide) prime_8 upper_8_337 lower_8_14

theorem upper_10_337 : Upper (oddPrimorial 10) 337 131 :=
  upper_step 9 29 337 131 0
    (by decide) prime_9 upper_9_337 lower_9_11

theorem lower_10_10 : Lower (oddPrimorial 10) 10 0 :=
  lower_trivial _ _

theorem upper_11_337 : Upper (oddPrimorial 11) 337 131 :=
  upper_step 10 31 337 131 0
    (by decide) prime_10 upper_10_337 lower_10_10

theorem upper_12_337 : Upper (oddPrimorial 12) 337 131 :=
  upper_step 11 37 337 131 0
    (by decide) prime_11 upper_11_337 lower_11_9

theorem upper_13_337 : Upper (oddPrimorial 13) 337 131 :=
  upper_step 12 41 337 131 0
    (by decide) prime_12 upper_12_337 lower_12_8

theorem lower_13_7 : Lower (oddPrimorial 13) 7 0 :=
  lower_trivial _ _

theorem upper_14_337 : Upper (oddPrimorial 14) 337 131 :=
  upper_step 13 43 337 131 0
    (by decide) prime_13 upper_13_337 lower_13_7

theorem upper_15_337 : Upper (oddPrimorial 15) 337 131 :=
  upper_step 14 47 337 131 0
    (by decide) prime_14 upper_14_337 lower_14_7

theorem upper_16_337 : Upper (oddPrimorial 16) 337 131 :=
  upper_step 15 53 337 131 0
    (by decide) prime_15 upper_15_337 lower_15_6

theorem upper_17_337 : Upper (oddPrimorial 17) 337 131 :=
  upper_step 16 59 337 131 0
    (by decide) prime_16 upper_16_337 lower_16_5

theorem upper_18_337 : Upper (oddPrimorial 18) 337 131 :=
  upper_step 17 61 337 131 0
    (by decide) prime_17 upper_17_337 lower_17_5

theorem upper_19_337 : Upper (oddPrimorial 19) 337 131 :=
  upper_step 18 67 337 131 0
    (by decide) prime_18 upper_18_337 lower_18_5

theorem upper_20_337 : Upper (oddPrimorial 20) 337 131 :=
  upper_step 19 71 337 131 0
    (by decide) prime_19 upper_19_337 lower_19_4

theorem upper_21_337 : Upper (oddPrimorial 21) 337 131 :=
  upper_step 20 73 337 131 0
    (by decide) prime_20 upper_20_337 lower_20_4

theorem upper_22_337 : Upper (oddPrimorial 22) 337 131 :=
  upper_step 21 79 337 131 0
    (by decide) prime_21 upper_21_337 lower_21_4

theorem upper_23_337 : Upper (oddPrimorial 23) 337 131 :=
  upper_step 22 83 337 131 0
    (by decide) prime_22 upper_22_337 lower_22_4

theorem upper_24_337 : Upper (oddPrimorial 24) 337 131 :=
  upper_step 23 89 337 131 0
    (by decide) prime_23 upper_23_337 lower_23_3

theorem upper_25_337 : Upper (oddPrimorial 25) 337 131 :=
  upper_step 24 97 337 131 0
    (by decide) prime_24 upper_24_337 lower_24_3

theorem upper_26_337 : Upper (oddPrimorial 26) 337 131 :=
  upper_step 25 101 337 131 0
    (by decide) prime_25 upper_25_337 lower_25_3

theorem upper_27_337 : Upper (oddPrimorial 27) 337 131 :=
  upper_step 26 103 337 131 0
    (by decide) prime_26 upper_26_337 lower_26_3

theorem upper_28_337 : Upper (oddPrimorial 28) 337 131 :=
  upper_step 27 107 337 131 0
    (by decide) prime_27 upper_27_337 lower_27_3

theorem upper_29_337 : Upper (oddPrimorial 29) 337 131 :=
  upper_step 28 109 337 131 0
    (by decide) prime_28 upper_28_337 lower_28_3

theorem lower_29_2 : Lower (oddPrimorial 29) 2 0 :=
  lower_trivial _ _

theorem upper_30_337 : Upper (oddPrimorial 30) 337 131 :=
  upper_step 29 113 337 131 0
    (by decide) prime_29 upper_29_337 lower_29_2

theorem upper_31_337 : Upper (oddPrimorial 31) 337 131 :=
  upper_step 30 127 337 131 0
    (by decide) prime_30 upper_30_337 lower_30_2

theorem upper_32_337 : Upper (oddPrimorial 32) 337 131 :=
  upper_step 31 131 337 131 0
    (by decide) prime_31 upper_31_337 lower_31_2

theorem upper_33_337 : Upper (oddPrimorial 33) 337 131 :=
  upper_step 32 137 337 131 0
    (by decide) prime_32 upper_32_337 lower_32_2

theorem upper_34_337 : Upper (oddPrimorial 34) 337 131 :=
  upper_step 33 139 337 131 0
    (by decide) prime_33 upper_33_337 lower_33_2

theorem upper_35_337 : Upper (oddPrimorial 35) 337 131 :=
  upper_step 34 149 337 131 0
    (by decide) prime_34 upper_34_337 lower_34_2

theorem upper_36_337 : Upper (oddPrimorial 36) 337 131 :=
  upper_step 35 151 337 131 0
    (by decide) prime_35 upper_35_337 lower_35_2

theorem upper_37_337 : Upper (oddPrimorial 37) 337 131 :=
  upper_step 36 157 337 131 0
    (by decide) prime_36 upper_36_337 lower_36_2

theorem upper_38_337 : Upper (oddPrimorial 38) 337 131 :=
  upper_step 37 163 337 131 0
    (by decide) prime_37 upper_37_337 lower_37_2

theorem upper_39_337 : Upper (oddPrimorial 39) 337 131 :=
  upper_step 38 167 337 131 0
    (by decide) prime_38 upper_38_337 lower_38_2

theorem upper_40_337 : Upper (oddPrimorial 40) 337 131 :=
  upper_step 39 173 337 131 0
    (by decide) prime_39 upper_39_337 lower_39_1

theorem upper_41_337 : Upper (oddPrimorial 41) 337 131 :=
  upper_step 40 179 337 131 0
    (by decide) prime_40 upper_40_337 lower_40_1

theorem upper_42_337 : Upper (oddPrimorial 42) 337 131 :=
  upper_step 41 181 337 131 0
    (by decide) prime_41 upper_41_337 lower_41_1

theorem upper_43_337 : Upper (oddPrimorial 43) 337 131 :=
  upper_step 42 191 337 131 0
    (by decide) prime_42 upper_42_337 lower_42_1

theorem upper_44_337 : Upper (oddPrimorial 44) 337 131 :=
  upper_step 43 193 337 131 0
    (by decide) prime_43 upper_43_337 lower_43_1

theorem upper_45_337 : Upper (oddPrimorial 45) 337 131 :=
  upper_step 44 197 337 131 0
    (by decide) prime_44 upper_44_337 lower_44_1

theorem upper_46_337 : Upper (oddPrimorial 46) 337 131 :=
  upper_step 45 199 337 131 0
    (by decide) prime_45 upper_45_337 lower_45_1

theorem upper_47_337 : Upper (oddPrimorial 47) 337 131 :=
  upper_step 46 211 337 131 0
    (by decide) prime_46 upper_46_337 lower_46_1

theorem upper_48_337 : Upper (oddPrimorial 48) 337 131 :=
  upper_step 47 223 337 131 0
    (by decide) prime_47 upper_47_337 lower_47_1

theorem upper_49_337 : Upper (oddPrimorial 49) 337 131 :=
  upper_step 48 227 337 131 0
    (by decide) prime_48 upper_48_337 lower_48_1

theorem upper_50_337 : Upper (oddPrimorial 50) 337 131 :=
  upper_step 49 229 337 131 0
    (by decide) prime_49 upper_49_337 lower_49_1

theorem upper_51_337 : Upper (oddPrimorial 51) 337 131 :=
  upper_step 50 233 337 131 0
    (by decide) prime_50 upper_50_337 lower_50_1

theorem upper_52_337 : Upper (oddPrimorial 52) 337 131 :=
  upper_step 51 239 337 131 0
    (by decide) prime_51 upper_51_337 lower_51_1

theorem upper_53_337 : Upper (oddPrimorial 53) 337 131 :=
  upper_step 52 241 337 131 0
    (by decide) prime_52 upper_52_337 lower_52_1

theorem lower_53_1 : Lower (oddPrimorial 53) 1 0 :=
  lower_trivial _ _

theorem upper_54_337 : Upper (oddPrimorial 54) 337 131 :=
  upper_step 53 251 337 131 0
    (by decide) prime_53 upper_53_337 lower_53_1

theorem lower_55_86553 : Lower (oddPrimorial 55) 86553 13616 :=
  lower_step 54 257 86553 13747 131
    (by decide) prime_54 lower_54_86553 upper_54_337

theorem upper_6_330 : Upper (oddPrimorial 6) 330 131 :=
  upper_base 330 131 wheel_upper_330

theorem upper_7_330 : Upper (oddPrimorial 7) 330 128 :=
  upper_step 6 17 330 131 3
    (by decide) prime_6 upper_6_330 lower_6_19

theorem upper_8_330 : Upper (oddPrimorial 8) 330 127 :=
  upper_step 7 19 330 128 1
    (by decide) prime_7 upper_7_330 lower_7_17

theorem upper_9_330 : Upper (oddPrimorial 9) 330 127 :=
  upper_step 8 23 330 127 0
    (by decide) prime_8 upper_8_330 lower_8_14

theorem upper_10_330 : Upper (oddPrimorial 10) 330 127 :=
  upper_step 9 29 330 127 0
    (by decide) prime_9 upper_9_330 lower_9_11

theorem upper_11_330 : Upper (oddPrimorial 11) 330 127 :=
  upper_step 10 31 330 127 0
    (by decide) prime_10 upper_10_330 lower_10_10

theorem lower_11_8 : Lower (oddPrimorial 11) 8 0 :=
  lower_trivial _ _

theorem upper_12_330 : Upper (oddPrimorial 12) 330 127 :=
  upper_step 11 37 330 127 0
    (by decide) prime_11 upper_11_330 lower_11_8

theorem upper_13_330 : Upper (oddPrimorial 13) 330 127 :=
  upper_step 12 41 330 127 0
    (by decide) prime_12 upper_12_330 lower_12_8

theorem upper_14_330 : Upper (oddPrimorial 14) 330 127 :=
  upper_step 13 43 330 127 0
    (by decide) prime_13 upper_13_330 lower_13_7

theorem upper_15_330 : Upper (oddPrimorial 15) 330 127 :=
  upper_step 14 47 330 127 0
    (by decide) prime_14 upper_14_330 lower_14_7

theorem upper_16_330 : Upper (oddPrimorial 16) 330 127 :=
  upper_step 15 53 330 127 0
    (by decide) prime_15 upper_15_330 lower_15_6

theorem upper_17_330 : Upper (oddPrimorial 17) 330 127 :=
  upper_step 16 59 330 127 0
    (by decide) prime_16 upper_16_330 lower_16_5

theorem upper_18_330 : Upper (oddPrimorial 18) 330 127 :=
  upper_step 17 61 330 127 0
    (by decide) prime_17 upper_17_330 lower_17_5

theorem lower_18_4 : Lower (oddPrimorial 18) 4 0 :=
  lower_trivial _ _

theorem upper_19_330 : Upper (oddPrimorial 19) 330 127 :=
  upper_step 18 67 330 127 0
    (by decide) prime_18 upper_18_330 lower_18_4

theorem upper_20_330 : Upper (oddPrimorial 20) 330 127 :=
  upper_step 19 71 330 127 0
    (by decide) prime_19 upper_19_330 lower_19_4

theorem upper_21_330 : Upper (oddPrimorial 21) 330 127 :=
  upper_step 20 73 330 127 0
    (by decide) prime_20 upper_20_330 lower_20_4

theorem upper_22_330 : Upper (oddPrimorial 22) 330 127 :=
  upper_step 21 79 330 127 0
    (by decide) prime_21 upper_21_330 lower_21_4

theorem lower_22_3 : Lower (oddPrimorial 22) 3 0 :=
  lower_trivial _ _

theorem upper_23_330 : Upper (oddPrimorial 23) 330 127 :=
  upper_step 22 83 330 127 0
    (by decide) prime_22 upper_22_330 lower_22_3

theorem upper_24_330 : Upper (oddPrimorial 24) 330 127 :=
  upper_step 23 89 330 127 0
    (by decide) prime_23 upper_23_330 lower_23_3

theorem upper_25_330 : Upper (oddPrimorial 25) 330 127 :=
  upper_step 24 97 330 127 0
    (by decide) prime_24 upper_24_330 lower_24_3

theorem upper_26_330 : Upper (oddPrimorial 26) 330 127 :=
  upper_step 25 101 330 127 0
    (by decide) prime_25 upper_25_330 lower_25_3

theorem upper_27_330 : Upper (oddPrimorial 27) 330 127 :=
  upper_step 26 103 330 127 0
    (by decide) prime_26 upper_26_330 lower_26_3

theorem upper_28_330 : Upper (oddPrimorial 28) 330 127 :=
  upper_step 27 107 330 127 0
    (by decide) prime_27 upper_27_330 lower_27_3

theorem upper_29_330 : Upper (oddPrimorial 29) 330 127 :=
  upper_step 28 109 330 127 0
    (by decide) prime_28 upper_28_330 lower_28_3

theorem upper_30_330 : Upper (oddPrimorial 30) 330 127 :=
  upper_step 29 113 330 127 0
    (by decide) prime_29 upper_29_330 lower_29_2

theorem upper_31_330 : Upper (oddPrimorial 31) 330 127 :=
  upper_step 30 127 330 127 0
    (by decide) prime_30 upper_30_330 lower_30_2

theorem upper_32_330 : Upper (oddPrimorial 32) 330 127 :=
  upper_step 31 131 330 127 0
    (by decide) prime_31 upper_31_330 lower_31_2

theorem upper_33_330 : Upper (oddPrimorial 33) 330 127 :=
  upper_step 32 137 330 127 0
    (by decide) prime_32 upper_32_330 lower_32_2

theorem upper_34_330 : Upper (oddPrimorial 34) 330 127 :=
  upper_step 33 139 330 127 0
    (by decide) prime_33 upper_33_330 lower_33_2

theorem upper_35_330 : Upper (oddPrimorial 35) 330 127 :=
  upper_step 34 149 330 127 0
    (by decide) prime_34 upper_34_330 lower_34_2

theorem upper_36_330 : Upper (oddPrimorial 36) 330 127 :=
  upper_step 35 151 330 127 0
    (by decide) prime_35 upper_35_330 lower_35_2

theorem upper_37_330 : Upper (oddPrimorial 37) 330 127 :=
  upper_step 36 157 330 127 0
    (by decide) prime_36 upper_36_330 lower_36_2

theorem upper_38_330 : Upper (oddPrimorial 38) 330 127 :=
  upper_step 37 163 330 127 0
    (by decide) prime_37 upper_37_330 lower_37_2

theorem lower_38_1 : Lower (oddPrimorial 38) 1 0 :=
  lower_trivial _ _

theorem upper_39_330 : Upper (oddPrimorial 39) 330 127 :=
  upper_step 38 167 330 127 0
    (by decide) prime_38 upper_38_330 lower_38_1

theorem upper_40_330 : Upper (oddPrimorial 40) 330 127 :=
  upper_step 39 173 330 127 0
    (by decide) prime_39 upper_39_330 lower_39_1

theorem upper_41_330 : Upper (oddPrimorial 41) 330 127 :=
  upper_step 40 179 330 127 0
    (by decide) prime_40 upper_40_330 lower_40_1

theorem upper_42_330 : Upper (oddPrimorial 42) 330 127 :=
  upper_step 41 181 330 127 0
    (by decide) prime_41 upper_41_330 lower_41_1

theorem upper_43_330 : Upper (oddPrimorial 43) 330 127 :=
  upper_step 42 191 330 127 0
    (by decide) prime_42 upper_42_330 lower_42_1

theorem upper_44_330 : Upper (oddPrimorial 44) 330 127 :=
  upper_step 43 193 330 127 0
    (by decide) prime_43 upper_43_330 lower_43_1

theorem upper_45_330 : Upper (oddPrimorial 45) 330 127 :=
  upper_step 44 197 330 127 0
    (by decide) prime_44 upper_44_330 lower_44_1

theorem upper_46_330 : Upper (oddPrimorial 46) 330 127 :=
  upper_step 45 199 330 127 0
    (by decide) prime_45 upper_45_330 lower_45_1

theorem upper_47_330 : Upper (oddPrimorial 47) 330 127 :=
  upper_step 46 211 330 127 0
    (by decide) prime_46 upper_46_330 lower_46_1

theorem upper_48_330 : Upper (oddPrimorial 48) 330 127 :=
  upper_step 47 223 330 127 0
    (by decide) prime_47 upper_47_330 lower_47_1

theorem upper_49_330 : Upper (oddPrimorial 49) 330 127 :=
  upper_step 48 227 330 127 0
    (by decide) prime_48 upper_48_330 lower_48_1

theorem upper_50_330 : Upper (oddPrimorial 50) 330 127 :=
  upper_step 49 229 330 127 0
    (by decide) prime_49 upper_49_330 lower_49_1

theorem upper_51_330 : Upper (oddPrimorial 51) 330 127 :=
  upper_step 50 233 330 127 0
    (by decide) prime_50 upper_50_330 lower_50_1

theorem upper_52_330 : Upper (oddPrimorial 52) 330 127 :=
  upper_step 51 239 330 127 0
    (by decide) prime_51 upper_51_330 lower_51_1

theorem upper_53_330 : Upper (oddPrimorial 53) 330 127 :=
  upper_step 52 241 330 127 0
    (by decide) prime_52 upper_52_330 lower_52_1

theorem upper_54_330 : Upper (oddPrimorial 54) 330 127 :=
  upper_step 53 251 330 127 0
    (by decide) prime_53 upper_53_330 lower_53_1

theorem lower_54_1 : Lower (oddPrimorial 54) 1 0 :=
  lower_trivial _ _

theorem upper_55_330 : Upper (oddPrimorial 55) 330 127 :=
  upper_step 54 257 330 127 0
    (by decide) prime_54 upper_54_330 lower_54_1

theorem lower_56_86553 : Lower (oddPrimorial 56) 86553 13489 :=
  lower_step 55 263 86553 13616 127
    (by decide) prime_55 lower_55_86553 upper_55_330

theorem upper_6_322 : Upper (oddPrimorial 6) 322 128 :=
  upper_base 322 128 wheel_upper_322

theorem upper_7_322 : Upper (oddPrimorial 7) 322 125 :=
  upper_step 6 17 322 128 3
    (by decide) prime_6 upper_6_322 lower_6_18

theorem lower_6_16 : Lower (oddPrimorial 6) 16 2 :=
  lower_base 16 2 wheel_lower_16

theorem lower_7_16 : Lower (oddPrimorial 7) 16 1 :=
  lower_step 6 17 16 2 1
    (by decide) prime_6 lower_6_16 upper_6_1

theorem upper_8_322 : Upper (oddPrimorial 8) 322 124 :=
  upper_step 7 19 322 125 1
    (by decide) prime_7 upper_7_322 lower_7_16

theorem upper_9_322 : Upper (oddPrimorial 9) 322 124 :=
  upper_step 8 23 322 124 0
    (by decide) prime_8 upper_8_322 lower_8_14

theorem upper_10_322 : Upper (oddPrimorial 10) 322 124 :=
  upper_step 9 29 322 124 0
    (by decide) prime_9 upper_9_322 lower_9_11

theorem upper_11_322 : Upper (oddPrimorial 11) 322 124 :=
  upper_step 10 31 322 124 0
    (by decide) prime_10 upper_10_322 lower_10_10

theorem upper_12_322 : Upper (oddPrimorial 12) 322 124 :=
  upper_step 11 37 322 124 0
    (by decide) prime_11 upper_11_322 lower_11_8

theorem lower_12_7 : Lower (oddPrimorial 12) 7 0 :=
  lower_trivial _ _

theorem upper_13_322 : Upper (oddPrimorial 13) 322 124 :=
  upper_step 12 41 322 124 0
    (by decide) prime_12 upper_12_322 lower_12_7

theorem upper_14_322 : Upper (oddPrimorial 14) 322 124 :=
  upper_step 13 43 322 124 0
    (by decide) prime_13 upper_13_322 lower_13_7

theorem lower_14_6 : Lower (oddPrimorial 14) 6 0 :=
  lower_trivial _ _

theorem upper_15_322 : Upper (oddPrimorial 15) 322 124 :=
  upper_step 14 47 322 124 0
    (by decide) prime_14 upper_14_322 lower_14_6

theorem upper_16_322 : Upper (oddPrimorial 16) 322 124 :=
  upper_step 15 53 322 124 0
    (by decide) prime_15 upper_15_322 lower_15_6

theorem upper_17_322 : Upper (oddPrimorial 17) 322 124 :=
  upper_step 16 59 322 124 0
    (by decide) prime_16 upper_16_322 lower_16_5

theorem upper_18_322 : Upper (oddPrimorial 18) 322 124 :=
  upper_step 17 61 322 124 0
    (by decide) prime_17 upper_17_322 lower_17_5

theorem upper_19_322 : Upper (oddPrimorial 19) 322 124 :=
  upper_step 18 67 322 124 0
    (by decide) prime_18 upper_18_322 lower_18_4

theorem upper_20_322 : Upper (oddPrimorial 20) 322 124 :=
  upper_step 19 71 322 124 0
    (by decide) prime_19 upper_19_322 lower_19_4

theorem upper_21_322 : Upper (oddPrimorial 21) 322 124 :=
  upper_step 20 73 322 124 0
    (by decide) prime_20 upper_20_322 lower_20_4

theorem upper_22_322 : Upper (oddPrimorial 22) 322 124 :=
  upper_step 21 79 322 124 0
    (by decide) prime_21 upper_21_322 lower_21_4

theorem upper_23_322 : Upper (oddPrimorial 23) 322 124 :=
  upper_step 22 83 322 124 0
    (by decide) prime_22 upper_22_322 lower_22_3

theorem upper_24_322 : Upper (oddPrimorial 24) 322 124 :=
  upper_step 23 89 322 124 0
    (by decide) prime_23 upper_23_322 lower_23_3

theorem upper_25_322 : Upper (oddPrimorial 25) 322 124 :=
  upper_step 24 97 322 124 0
    (by decide) prime_24 upper_24_322 lower_24_3

theorem upper_26_322 : Upper (oddPrimorial 26) 322 124 :=
  upper_step 25 101 322 124 0
    (by decide) prime_25 upper_25_322 lower_25_3

theorem upper_27_322 : Upper (oddPrimorial 27) 322 124 :=
  upper_step 26 103 322 124 0
    (by decide) prime_26 upper_26_322 lower_26_3

theorem upper_28_322 : Upper (oddPrimorial 28) 322 124 :=
  upper_step 27 107 322 124 0
    (by decide) prime_27 upper_27_322 lower_27_3

theorem lower_28_2 : Lower (oddPrimorial 28) 2 0 :=
  lower_trivial _ _

theorem upper_29_322 : Upper (oddPrimorial 29) 322 124 :=
  upper_step 28 109 322 124 0
    (by decide) prime_28 upper_28_322 lower_28_2

theorem upper_30_322 : Upper (oddPrimorial 30) 322 124 :=
  upper_step 29 113 322 124 0
    (by decide) prime_29 upper_29_322 lower_29_2

theorem upper_31_322 : Upper (oddPrimorial 31) 322 124 :=
  upper_step 30 127 322 124 0
    (by decide) prime_30 upper_30_322 lower_30_2

theorem upper_32_322 : Upper (oddPrimorial 32) 322 124 :=
  upper_step 31 131 322 124 0
    (by decide) prime_31 upper_31_322 lower_31_2

theorem upper_33_322 : Upper (oddPrimorial 33) 322 124 :=
  upper_step 32 137 322 124 0
    (by decide) prime_32 upper_32_322 lower_32_2

theorem upper_34_322 : Upper (oddPrimorial 34) 322 124 :=
  upper_step 33 139 322 124 0
    (by decide) prime_33 upper_33_322 lower_33_2

theorem upper_35_322 : Upper (oddPrimorial 35) 322 124 :=
  upper_step 34 149 322 124 0
    (by decide) prime_34 upper_34_322 lower_34_2

theorem upper_36_322 : Upper (oddPrimorial 36) 322 124 :=
  upper_step 35 151 322 124 0
    (by decide) prime_35 upper_35_322 lower_35_2

theorem upper_37_322 : Upper (oddPrimorial 37) 322 124 :=
  upper_step 36 157 322 124 0
    (by decide) prime_36 upper_36_322 lower_36_2

theorem lower_37_1 : Lower (oddPrimorial 37) 1 0 :=
  lower_trivial _ _

theorem upper_38_322 : Upper (oddPrimorial 38) 322 124 :=
  upper_step 37 163 322 124 0
    (by decide) prime_37 upper_37_322 lower_37_1

theorem upper_39_322 : Upper (oddPrimorial 39) 322 124 :=
  upper_step 38 167 322 124 0
    (by decide) prime_38 upper_38_322 lower_38_1

theorem upper_40_322 : Upper (oddPrimorial 40) 322 124 :=
  upper_step 39 173 322 124 0
    (by decide) prime_39 upper_39_322 lower_39_1

theorem upper_41_322 : Upper (oddPrimorial 41) 322 124 :=
  upper_step 40 179 322 124 0
    (by decide) prime_40 upper_40_322 lower_40_1

theorem upper_42_322 : Upper (oddPrimorial 42) 322 124 :=
  upper_step 41 181 322 124 0
    (by decide) prime_41 upper_41_322 lower_41_1

theorem upper_43_322 : Upper (oddPrimorial 43) 322 124 :=
  upper_step 42 191 322 124 0
    (by decide) prime_42 upper_42_322 lower_42_1

theorem upper_44_322 : Upper (oddPrimorial 44) 322 124 :=
  upper_step 43 193 322 124 0
    (by decide) prime_43 upper_43_322 lower_43_1

theorem upper_45_322 : Upper (oddPrimorial 45) 322 124 :=
  upper_step 44 197 322 124 0
    (by decide) prime_44 upper_44_322 lower_44_1

theorem upper_46_322 : Upper (oddPrimorial 46) 322 124 :=
  upper_step 45 199 322 124 0
    (by decide) prime_45 upper_45_322 lower_45_1

theorem upper_47_322 : Upper (oddPrimorial 47) 322 124 :=
  upper_step 46 211 322 124 0
    (by decide) prime_46 upper_46_322 lower_46_1

theorem upper_48_322 : Upper (oddPrimorial 48) 322 124 :=
  upper_step 47 223 322 124 0
    (by decide) prime_47 upper_47_322 lower_47_1

theorem upper_49_322 : Upper (oddPrimorial 49) 322 124 :=
  upper_step 48 227 322 124 0
    (by decide) prime_48 upper_48_322 lower_48_1

theorem upper_50_322 : Upper (oddPrimorial 50) 322 124 :=
  upper_step 49 229 322 124 0
    (by decide) prime_49 upper_49_322 lower_49_1

theorem upper_51_322 : Upper (oddPrimorial 51) 322 124 :=
  upper_step 50 233 322 124 0
    (by decide) prime_50 upper_50_322 lower_50_1

theorem upper_52_322 : Upper (oddPrimorial 52) 322 124 :=
  upper_step 51 239 322 124 0
    (by decide) prime_51 upper_51_322 lower_51_1

theorem upper_53_322 : Upper (oddPrimorial 53) 322 124 :=
  upper_step 52 241 322 124 0
    (by decide) prime_52 upper_52_322 lower_52_1

theorem upper_54_322 : Upper (oddPrimorial 54) 322 124 :=
  upper_step 53 251 322 124 0
    (by decide) prime_53 upper_53_322 lower_53_1

theorem upper_55_322 : Upper (oddPrimorial 55) 322 124 :=
  upper_step 54 257 322 124 0
    (by decide) prime_54 upper_54_322 lower_54_1

theorem lower_55_1 : Lower (oddPrimorial 55) 1 0 :=
  lower_trivial _ _

theorem upper_56_322 : Upper (oddPrimorial 56) 322 124 :=
  upper_step 55 263 322 124 0
    (by decide) prime_55 upper_55_322 lower_55_1

theorem lower_57_86553 : Lower (oddPrimorial 57) 86553 13365 :=
  lower_step 56 269 86553 13489 124
    (by decide) prime_56 lower_56_86553 upper_56_322

theorem upper_6_320 : Upper (oddPrimorial 6) 320 129 :=
  upper_base 320 129 wheel_upper_320

theorem upper_7_320 : Upper (oddPrimorial 7) 320 126 :=
  upper_step 6 17 320 129 3
    (by decide) prime_6 upper_6_320 lower_6_18

theorem upper_8_320 : Upper (oddPrimorial 8) 320 125 :=
  upper_step 7 19 320 126 1
    (by decide) prime_7 upper_7_320 lower_7_16

theorem lower_8_13 : Lower (oddPrimorial 8) 13 0 :=
  lower_trivial _ _

theorem upper_9_320 : Upper (oddPrimorial 9) 320 125 :=
  upper_step 8 23 320 125 0
    (by decide) prime_8 upper_8_320 lower_8_13

theorem upper_10_320 : Upper (oddPrimorial 10) 320 125 :=
  upper_step 9 29 320 125 0
    (by decide) prime_9 upper_9_320 lower_9_11

theorem upper_11_320 : Upper (oddPrimorial 11) 320 125 :=
  upper_step 10 31 320 125 0
    (by decide) prime_10 upper_10_320 lower_10_10

theorem upper_12_320 : Upper (oddPrimorial 12) 320 125 :=
  upper_step 11 37 320 125 0
    (by decide) prime_11 upper_11_320 lower_11_8

theorem upper_13_320 : Upper (oddPrimorial 13) 320 125 :=
  upper_step 12 41 320 125 0
    (by decide) prime_12 upper_12_320 lower_12_7

theorem upper_14_320 : Upper (oddPrimorial 14) 320 125 :=
  upper_step 13 43 320 125 0
    (by decide) prime_13 upper_13_320 lower_13_7

theorem upper_15_320 : Upper (oddPrimorial 15) 320 125 :=
  upper_step 14 47 320 125 0
    (by decide) prime_14 upper_14_320 lower_14_6

theorem upper_16_320 : Upper (oddPrimorial 16) 320 125 :=
  upper_step 15 53 320 125 0
    (by decide) prime_15 upper_15_320 lower_15_6

theorem upper_17_320 : Upper (oddPrimorial 17) 320 125 :=
  upper_step 16 59 320 125 0
    (by decide) prime_16 upper_16_320 lower_16_5

theorem upper_18_320 : Upper (oddPrimorial 18) 320 125 :=
  upper_step 17 61 320 125 0
    (by decide) prime_17 upper_17_320 lower_17_5

theorem upper_19_320 : Upper (oddPrimorial 19) 320 125 :=
  upper_step 18 67 320 125 0
    (by decide) prime_18 upper_18_320 lower_18_4

theorem upper_20_320 : Upper (oddPrimorial 20) 320 125 :=
  upper_step 19 71 320 125 0
    (by decide) prime_19 upper_19_320 lower_19_4

theorem upper_21_320 : Upper (oddPrimorial 21) 320 125 :=
  upper_step 20 73 320 125 0
    (by decide) prime_20 upper_20_320 lower_20_4

theorem upper_22_320 : Upper (oddPrimorial 22) 320 125 :=
  upper_step 21 79 320 125 0
    (by decide) prime_21 upper_21_320 lower_21_4

theorem upper_23_320 : Upper (oddPrimorial 23) 320 125 :=
  upper_step 22 83 320 125 0
    (by decide) prime_22 upper_22_320 lower_22_3

theorem upper_24_320 : Upper (oddPrimorial 24) 320 125 :=
  upper_step 23 89 320 125 0
    (by decide) prime_23 upper_23_320 lower_23_3

theorem upper_25_320 : Upper (oddPrimorial 25) 320 125 :=
  upper_step 24 97 320 125 0
    (by decide) prime_24 upper_24_320 lower_24_3

theorem upper_26_320 : Upper (oddPrimorial 26) 320 125 :=
  upper_step 25 101 320 125 0
    (by decide) prime_25 upper_25_320 lower_25_3

theorem upper_27_320 : Upper (oddPrimorial 27) 320 125 :=
  upper_step 26 103 320 125 0
    (by decide) prime_26 upper_26_320 lower_26_3

theorem lower_27_2 : Lower (oddPrimorial 27) 2 0 :=
  lower_trivial _ _

theorem upper_28_320 : Upper (oddPrimorial 28) 320 125 :=
  upper_step 27 107 320 125 0
    (by decide) prime_27 upper_27_320 lower_27_2

theorem upper_29_320 : Upper (oddPrimorial 29) 320 125 :=
  upper_step 28 109 320 125 0
    (by decide) prime_28 upper_28_320 lower_28_2

theorem upper_30_320 : Upper (oddPrimorial 30) 320 125 :=
  upper_step 29 113 320 125 0
    (by decide) prime_29 upper_29_320 lower_29_2

theorem upper_31_320 : Upper (oddPrimorial 31) 320 125 :=
  upper_step 30 127 320 125 0
    (by decide) prime_30 upper_30_320 lower_30_2

theorem upper_32_320 : Upper (oddPrimorial 32) 320 125 :=
  upper_step 31 131 320 125 0
    (by decide) prime_31 upper_31_320 lower_31_2

theorem upper_33_320 : Upper (oddPrimorial 33) 320 125 :=
  upper_step 32 137 320 125 0
    (by decide) prime_32 upper_32_320 lower_32_2

end JacobsthalH434
