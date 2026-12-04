import H434.Sieve02


namespace JacobsthalH434
open JacobsthalFormal

theorem upper_21_661 : Upper (oddPrimorial 21) 661 237 :=
  upper_step 20 73 661 237 0
    (by decide) prime_20 upper_20_661 lower_20_9

theorem upper_22_661 : Upper (oddPrimorial 22) 661 237 :=
  upper_step 21 79 661 237 0
    (by decide) prime_21 upper_21_661 lower_21_8

theorem lower_22_7 : Lower (oddPrimorial 22) 7 0 :=
  lower_trivial _ _

theorem upper_23_661 : Upper (oddPrimorial 23) 661 237 :=
  upper_step 22 83 661 237 0
    (by decide) prime_22 upper_22_661 lower_22_7

theorem upper_24_661 : Upper (oddPrimorial 24) 661 237 :=
  upper_step 23 89 661 237 0
    (by decide) prime_23 upper_23_661 lower_23_7

theorem lower_24_6 : Lower (oddPrimorial 24) 6 0 :=
  lower_trivial _ _

theorem upper_25_661 : Upper (oddPrimorial 25) 661 237 :=
  upper_step 24 97 661 237 0
    (by decide) prime_24 upper_24_661 lower_24_6

theorem upper_26_661 : Upper (oddPrimorial 26) 661 237 :=
  upper_step 25 101 661 237 0
    (by decide) prime_25 upper_25_661 lower_25_6

theorem upper_27_661 : Upper (oddPrimorial 27) 661 237 :=
  upper_step 26 103 661 237 0
    (by decide) prime_26 upper_26_661 lower_26_6

theorem upper_28_661 : Upper (oddPrimorial 28) 661 237 :=
  upper_step 27 107 661 237 0
    (by decide) prime_27 upper_27_661 lower_27_6

theorem upper_29_661 : Upper (oddPrimorial 29) 661 237 :=
  upper_step 28 109 661 237 0
    (by decide) prime_28 upper_28_661 lower_28_6

theorem lower_29_5 : Lower (oddPrimorial 29) 5 0 :=
  lower_trivial _ _

theorem upper_30_661 : Upper (oddPrimorial 30) 661 237 :=
  upper_step 29 113 661 237 0
    (by decide) prime_29 upper_29_661 lower_29_5

theorem lower_30_5 : Lower (oddPrimorial 30) 5 0 :=
  lower_trivial _ _

theorem upper_31_661 : Upper (oddPrimorial 31) 661 237 :=
  upper_step 30 127 661 237 0
    (by decide) prime_30 upper_30_661 lower_30_5

theorem lower_32_86553 : Lower (oddPrimorial 32) 86553 17560 :=
  lower_step 31 131 86553 17797 237
    (by decide) prime_31 lower_31_86553 upper_31_661

theorem upper_6_632 : Upper (oddPrimorial 6) 632 249 :=
  upper_base 632 249 wheel_upper_632

theorem upper_7_632 : Upper (oddPrimorial 7) 632 238 :=
  upper_step 6 17 632 249 11
    (by decide) prime_6 upper_6_632 lower_6_37

theorem upper_8_632 : Upper (oddPrimorial 8) 632 230 :=
  upper_step 7 19 632 238 8
    (by decide) prime_7 upper_7_632 lower_7_33

theorem upper_9_632 : Upper (oddPrimorial 9) 632 227 :=
  upper_step 8 23 632 230 3
    (by decide) prime_8 upper_8_632 lower_8_27

theorem lower_9_21 : Lower (oddPrimorial 9) 21 0 :=
  lower_trivial _ _

theorem upper_10_632 : Upper (oddPrimorial 10) 632 227 :=
  upper_step 9 29 632 227 0
    (by decide) prime_9 upper_9_632 lower_9_21

theorem lower_10_20 : Lower (oddPrimorial 10) 20 0 :=
  lower_trivial _ _

theorem upper_11_632 : Upper (oddPrimorial 11) 632 227 :=
  upper_step 10 31 632 227 0
    (by decide) prime_10 upper_10_632 lower_10_20

theorem upper_12_632 : Upper (oddPrimorial 12) 632 227 :=
  upper_step 11 37 632 227 0
    (by decide) prime_11 upper_11_632 lower_11_17

theorem lower_12_15 : Lower (oddPrimorial 12) 15 0 :=
  lower_trivial _ _

theorem upper_13_632 : Upper (oddPrimorial 13) 632 227 :=
  upper_step 12 41 632 227 0
    (by decide) prime_12 upper_12_632 lower_12_15

theorem lower_13_14 : Lower (oddPrimorial 13) 14 0 :=
  lower_trivial _ _

theorem upper_14_632 : Upper (oddPrimorial 14) 632 227 :=
  upper_step 13 43 632 227 0
    (by decide) prime_13 upper_13_632 lower_13_14

theorem lower_14_13 : Lower (oddPrimorial 14) 13 0 :=
  lower_trivial _ _

theorem upper_15_632 : Upper (oddPrimorial 15) 632 227 :=
  upper_step 14 47 632 227 0
    (by decide) prime_14 upper_14_632 lower_14_13

theorem lower_15_11 : Lower (oddPrimorial 15) 11 0 :=
  lower_trivial _ _

theorem upper_16_632 : Upper (oddPrimorial 16) 632 227 :=
  upper_step 15 53 632 227 0
    (by decide) prime_15 upper_15_632 lower_15_11

theorem lower_16_10 : Lower (oddPrimorial 16) 10 0 :=
  lower_trivial _ _

theorem upper_17_632 : Upper (oddPrimorial 17) 632 227 :=
  upper_step 16 59 632 227 0
    (by decide) prime_16 upper_16_632 lower_16_10

theorem upper_18_632 : Upper (oddPrimorial 18) 632 227 :=
  upper_step 17 61 632 227 0
    (by decide) prime_17 upper_17_632 lower_17_10

theorem upper_19_632 : Upper (oddPrimorial 19) 632 227 :=
  upper_step 18 67 632 227 0
    (by decide) prime_18 upper_18_632 lower_18_9

theorem lower_19_8 : Lower (oddPrimorial 19) 8 0 :=
  lower_trivial _ _

theorem upper_20_632 : Upper (oddPrimorial 20) 632 227 :=
  upper_step 19 71 632 227 0
    (by decide) prime_19 upper_19_632 lower_19_8

theorem lower_20_8 : Lower (oddPrimorial 20) 8 0 :=
  lower_trivial _ _

theorem upper_21_632 : Upper (oddPrimorial 21) 632 227 :=
  upper_step 20 73 632 227 0
    (by decide) prime_20 upper_20_632 lower_20_8

theorem upper_22_632 : Upper (oddPrimorial 22) 632 227 :=
  upper_step 21 79 632 227 0
    (by decide) prime_21 upper_21_632 lower_21_8

theorem upper_23_632 : Upper (oddPrimorial 23) 632 227 :=
  upper_step 22 83 632 227 0
    (by decide) prime_22 upper_22_632 lower_22_7

theorem upper_24_632 : Upper (oddPrimorial 24) 632 227 :=
  upper_step 23 89 632 227 0
    (by decide) prime_23 upper_23_632 lower_23_7

theorem upper_25_632 : Upper (oddPrimorial 25) 632 227 :=
  upper_step 24 97 632 227 0
    (by decide) prime_24 upper_24_632 lower_24_6

theorem upper_26_632 : Upper (oddPrimorial 26) 632 227 :=
  upper_step 25 101 632 227 0
    (by decide) prime_25 upper_25_632 lower_25_6

theorem upper_27_632 : Upper (oddPrimorial 27) 632 227 :=
  upper_step 26 103 632 227 0
    (by decide) prime_26 upper_26_632 lower_26_6

theorem lower_27_5 : Lower (oddPrimorial 27) 5 0 :=
  lower_trivial _ _

theorem upper_28_632 : Upper (oddPrimorial 28) 632 227 :=
  upper_step 27 107 632 227 0
    (by decide) prime_27 upper_27_632 lower_27_5

theorem lower_28_5 : Lower (oddPrimorial 28) 5 0 :=
  lower_trivial _ _

theorem upper_29_632 : Upper (oddPrimorial 29) 632 227 :=
  upper_step 28 109 632 227 0
    (by decide) prime_28 upper_28_632 lower_28_5

theorem upper_30_632 : Upper (oddPrimorial 30) 632 227 :=
  upper_step 29 113 632 227 0
    (by decide) prime_29 upper_29_632 lower_29_5

theorem lower_30_4 : Lower (oddPrimorial 30) 4 0 :=
  lower_trivial _ _

theorem upper_31_632 : Upper (oddPrimorial 31) 632 227 :=
  upper_step 30 127 632 227 0
    (by decide) prime_30 upper_30_632 lower_30_4

theorem lower_31_4 : Lower (oddPrimorial 31) 4 0 :=
  lower_trivial _ _

theorem upper_32_632 : Upper (oddPrimorial 32) 632 227 :=
  upper_step 31 131 632 227 0
    (by decide) prime_31 upper_31_632 lower_31_4

theorem lower_33_86553 : Lower (oddPrimorial 33) 86553 17333 :=
  lower_step 32 137 86553 17560 227
    (by decide) prime_32 lower_32_86553 upper_32_632

theorem upper_6_623 : Upper (oddPrimorial 6) 623 245 :=
  upper_base 623 245 wheel_upper_623

theorem upper_7_623 : Upper (oddPrimorial 7) 623 234 :=
  upper_step 6 17 623 245 11
    (by decide) prime_6 upper_6_623 lower_6_36

theorem lower_6_32 : Lower (oddPrimorial 6) 32 9 :=
  lower_base 32 9 wheel_lower_32

theorem lower_7_32 : Lower (oddPrimorial 7) 32 7 :=
  lower_step 6 17 32 9 2
    (by decide) prime_6 lower_6_32 upper_6_2

theorem upper_8_623 : Upper (oddPrimorial 8) 623 227 :=
  upper_step 7 19 623 234 7
    (by decide) prime_7 upper_7_623 lower_7_32

theorem upper_9_623 : Upper (oddPrimorial 9) 623 224 :=
  upper_step 8 23 623 227 3
    (by decide) prime_8 upper_8_623 lower_8_27

theorem upper_10_623 : Upper (oddPrimorial 10) 623 224 :=
  upper_step 9 29 623 224 0
    (by decide) prime_9 upper_9_623 lower_9_21

theorem upper_11_623 : Upper (oddPrimorial 11) 623 224 :=
  upper_step 10 31 623 224 0
    (by decide) prime_10 upper_10_623 lower_10_20

theorem lower_11_16 : Lower (oddPrimorial 11) 16 0 :=
  lower_trivial _ _

theorem upper_12_623 : Upper (oddPrimorial 12) 623 224 :=
  upper_step 11 37 623 224 0
    (by decide) prime_11 upper_11_623 lower_11_16

theorem upper_13_623 : Upper (oddPrimorial 13) 623 224 :=
  upper_step 12 41 623 224 0
    (by decide) prime_12 upper_12_623 lower_12_15

theorem upper_14_623 : Upper (oddPrimorial 14) 623 224 :=
  upper_step 13 43 623 224 0
    (by decide) prime_13 upper_13_623 lower_13_14

theorem upper_15_623 : Upper (oddPrimorial 15) 623 224 :=
  upper_step 14 47 623 224 0
    (by decide) prime_14 upper_14_623 lower_14_13

theorem upper_16_623 : Upper (oddPrimorial 16) 623 224 :=
  upper_step 15 53 623 224 0
    (by decide) prime_15 upper_15_623 lower_15_11

theorem upper_17_623 : Upper (oddPrimorial 17) 623 224 :=
  upper_step 16 59 623 224 0
    (by decide) prime_16 upper_16_623 lower_16_10

theorem upper_18_623 : Upper (oddPrimorial 18) 623 224 :=
  upper_step 17 61 623 224 0
    (by decide) prime_17 upper_17_623 lower_17_10

theorem upper_19_623 : Upper (oddPrimorial 19) 623 224 :=
  upper_step 18 67 623 224 0
    (by decide) prime_18 upper_18_623 lower_18_9

theorem upper_20_623 : Upper (oddPrimorial 20) 623 224 :=
  upper_step 19 71 623 224 0
    (by decide) prime_19 upper_19_623 lower_19_8

theorem upper_21_623 : Upper (oddPrimorial 21) 623 224 :=
  upper_step 20 73 623 224 0
    (by decide) prime_20 upper_20_623 lower_20_8

theorem lower_21_7 : Lower (oddPrimorial 21) 7 0 :=
  lower_trivial _ _

theorem upper_22_623 : Upper (oddPrimorial 22) 623 224 :=
  upper_step 21 79 623 224 0
    (by decide) prime_21 upper_21_623 lower_21_7

theorem upper_23_623 : Upper (oddPrimorial 23) 623 224 :=
  upper_step 22 83 623 224 0
    (by decide) prime_22 upper_22_623 lower_22_7

theorem upper_24_623 : Upper (oddPrimorial 24) 623 224 :=
  upper_step 23 89 623 224 0
    (by decide) prime_23 upper_23_623 lower_23_7

theorem upper_25_623 : Upper (oddPrimorial 25) 623 224 :=
  upper_step 24 97 623 224 0
    (by decide) prime_24 upper_24_623 lower_24_6

theorem upper_26_623 : Upper (oddPrimorial 26) 623 224 :=
  upper_step 25 101 623 224 0
    (by decide) prime_25 upper_25_623 lower_25_6

theorem upper_27_623 : Upper (oddPrimorial 27) 623 224 :=
  upper_step 26 103 623 224 0
    (by decide) prime_26 upper_26_623 lower_26_6

theorem upper_28_623 : Upper (oddPrimorial 28) 623 224 :=
  upper_step 27 107 623 224 0
    (by decide) prime_27 upper_27_623 lower_27_5

theorem upper_29_623 : Upper (oddPrimorial 29) 623 224 :=
  upper_step 28 109 623 224 0
    (by decide) prime_28 upper_28_623 lower_28_5

theorem upper_30_623 : Upper (oddPrimorial 30) 623 224 :=
  upper_step 29 113 623 224 0
    (by decide) prime_29 upper_29_623 lower_29_5

theorem upper_31_623 : Upper (oddPrimorial 31) 623 224 :=
  upper_step 30 127 623 224 0
    (by decide) prime_30 upper_30_623 lower_30_4

theorem upper_32_623 : Upper (oddPrimorial 32) 623 224 :=
  upper_step 31 131 623 224 0
    (by decide) prime_31 upper_31_623 lower_31_4

theorem lower_32_4 : Lower (oddPrimorial 32) 4 0 :=
  lower_trivial _ _

theorem upper_33_623 : Upper (oddPrimorial 33) 623 224 :=
  upper_step 32 137 623 224 0
    (by decide) prime_32 upper_32_623 lower_32_4

theorem lower_34_86553 : Lower (oddPrimorial 34) 86553 17109 :=
  lower_step 33 139 86553 17333 224
    (by decide) prime_33 lower_33_86553 upper_33_623

theorem upper_6_581 : Upper (oddPrimorial 6) 581 228 :=
  upper_base 581 228 wheel_upper_581

theorem upper_7_581 : Upper (oddPrimorial 7) 581 218 :=
  upper_step 6 17 581 228 10
    (by decide) prime_6 upper_6_581 lower_6_34

theorem upper_8_581 : Upper (oddPrimorial 8) 581 212 :=
  upper_step 7 19 581 218 6
    (by decide) prime_7 upper_7_581 lower_7_30

theorem lower_6_25 : Lower (oddPrimorial 6) 25 6 :=
  lower_base 25 6 wheel_lower_25

theorem lower_7_25 : Lower (oddPrimorial 7) 25 4 :=
  lower_step 6 17 25 6 2
    (by decide) prime_6 lower_6_25 upper_6_2

theorem lower_8_25 : Lower (oddPrimorial 8) 25 2 :=
  lower_step 7 19 25 4 2
    (by decide) prime_7 lower_7_25 upper_7_2

theorem upper_9_581 : Upper (oddPrimorial 9) 581 210 :=
  upper_step 8 23 581 212 2
    (by decide) prime_8 upper_8_581 lower_8_25

theorem lower_9_20 : Lower (oddPrimorial 9) 20 0 :=
  lower_trivial _ _

theorem upper_10_581 : Upper (oddPrimorial 10) 581 210 :=
  upper_step 9 29 581 210 0
    (by decide) prime_9 upper_9_581 lower_9_20

theorem lower_10_18 : Lower (oddPrimorial 10) 18 0 :=
  lower_trivial _ _

theorem upper_11_581 : Upper (oddPrimorial 11) 581 210 :=
  upper_step 10 31 581 210 0
    (by decide) prime_10 upper_10_581 lower_10_18

theorem lower_11_15 : Lower (oddPrimorial 11) 15 0 :=
  lower_trivial _ _

theorem upper_12_581 : Upper (oddPrimorial 12) 581 210 :=
  upper_step 11 37 581 210 0
    (by decide) prime_11 upper_11_581 lower_11_15

theorem lower_12_14 : Lower (oddPrimorial 12) 14 0 :=
  lower_trivial _ _

theorem upper_13_581 : Upper (oddPrimorial 13) 581 210 :=
  upper_step 12 41 581 210 0
    (by decide) prime_12 upper_12_581 lower_12_14

theorem lower_13_13 : Lower (oddPrimorial 13) 13 0 :=
  lower_trivial _ _

theorem upper_14_581 : Upper (oddPrimorial 14) 581 210 :=
  upper_step 13 43 581 210 0
    (by decide) prime_13 upper_13_581 lower_13_13

theorem lower_14_12 : Lower (oddPrimorial 14) 12 0 :=
  lower_trivial _ _

theorem upper_15_581 : Upper (oddPrimorial 15) 581 210 :=
  upper_step 14 47 581 210 0
    (by decide) prime_14 upper_14_581 lower_14_12

theorem lower_15_10 : Lower (oddPrimorial 15) 10 0 :=
  lower_trivial _ _

theorem upper_16_581 : Upper (oddPrimorial 16) 581 210 :=
  upper_step 15 53 581 210 0
    (by decide) prime_15 upper_15_581 lower_15_10

theorem lower_16_9 : Lower (oddPrimorial 16) 9 0 :=
  lower_trivial _ _

theorem upper_17_581 : Upper (oddPrimorial 17) 581 210 :=
  upper_step 16 59 581 210 0
    (by decide) prime_16 upper_16_581 lower_16_9

theorem lower_17_9 : Lower (oddPrimorial 17) 9 0 :=
  lower_trivial _ _

theorem upper_18_581 : Upper (oddPrimorial 18) 581 210 :=
  upper_step 17 61 581 210 0
    (by decide) prime_17 upper_17_581 lower_17_9

theorem lower_18_8 : Lower (oddPrimorial 18) 8 0 :=
  lower_trivial _ _

theorem upper_19_581 : Upper (oddPrimorial 19) 581 210 :=
  upper_step 18 67 581 210 0
    (by decide) prime_18 upper_18_581 lower_18_8

theorem upper_20_581 : Upper (oddPrimorial 20) 581 210 :=
  upper_step 19 71 581 210 0
    (by decide) prime_19 upper_19_581 lower_19_8

theorem lower_20_7 : Lower (oddPrimorial 20) 7 0 :=
  lower_trivial _ _

theorem upper_21_581 : Upper (oddPrimorial 21) 581 210 :=
  upper_step 20 73 581 210 0
    (by decide) prime_20 upper_20_581 lower_20_7

theorem upper_22_581 : Upper (oddPrimorial 22) 581 210 :=
  upper_step 21 79 581 210 0
    (by decide) prime_21 upper_21_581 lower_21_7

theorem upper_23_581 : Upper (oddPrimorial 23) 581 210 :=
  upper_step 22 83 581 210 0
    (by decide) prime_22 upper_22_581 lower_22_7

theorem lower_23_6 : Lower (oddPrimorial 23) 6 0 :=
  lower_trivial _ _

theorem upper_24_581 : Upper (oddPrimorial 24) 581 210 :=
  upper_step 23 89 581 210 0
    (by decide) prime_23 upper_23_581 lower_23_6

theorem lower_24_5 : Lower (oddPrimorial 24) 5 0 :=
  lower_trivial _ _

theorem upper_25_581 : Upper (oddPrimorial 25) 581 210 :=
  upper_step 24 97 581 210 0
    (by decide) prime_24 upper_24_581 lower_24_5

theorem lower_25_5 : Lower (oddPrimorial 25) 5 0 :=
  lower_trivial _ _

theorem upper_26_581 : Upper (oddPrimorial 26) 581 210 :=
  upper_step 25 101 581 210 0
    (by decide) prime_25 upper_25_581 lower_25_5

theorem lower_26_5 : Lower (oddPrimorial 26) 5 0 :=
  lower_trivial _ _

theorem upper_27_581 : Upper (oddPrimorial 27) 581 210 :=
  upper_step 26 103 581 210 0
    (by decide) prime_26 upper_26_581 lower_26_5

theorem upper_28_581 : Upper (oddPrimorial 28) 581 210 :=
  upper_step 27 107 581 210 0
    (by decide) prime_27 upper_27_581 lower_27_5

theorem upper_29_581 : Upper (oddPrimorial 29) 581 210 :=
  upper_step 28 109 581 210 0
    (by decide) prime_28 upper_28_581 lower_28_5

theorem upper_30_581 : Upper (oddPrimorial 30) 581 210 :=
  upper_step 29 113 581 210 0
    (by decide) prime_29 upper_29_581 lower_29_5

theorem upper_31_581 : Upper (oddPrimorial 31) 581 210 :=
  upper_step 30 127 581 210 0
    (by decide) prime_30 upper_30_581 lower_30_4

theorem upper_32_581 : Upper (oddPrimorial 32) 581 210 :=
  upper_step 31 131 581 210 0
    (by decide) prime_31 upper_31_581 lower_31_4

theorem upper_33_581 : Upper (oddPrimorial 33) 581 210 :=
  upper_step 32 137 581 210 0
    (by decide) prime_32 upper_32_581 lower_32_4

theorem lower_33_4 : Lower (oddPrimorial 33) 4 0 :=
  lower_trivial _ _

theorem upper_34_581 : Upper (oddPrimorial 34) 581 210 :=
  upper_step 33 139 581 210 0
    (by decide) prime_33 upper_33_581 lower_33_4

theorem lower_35_86553 : Lower (oddPrimorial 35) 86553 16899 :=
  lower_step 34 149 86553 17109 210
    (by decide) prime_34 lower_34_86553 upper_34_581

theorem upper_6_574 : Upper (oddPrimorial 6) 574 225 :=
  upper_base 574 225 wheel_upper_574

theorem upper_7_574 : Upper (oddPrimorial 7) 574 215 :=
  upper_step 6 17 574 225 10
    (by decide) prime_6 upper_6_574 lower_6_33

theorem upper_8_574 : Upper (oddPrimorial 8) 574 209 :=
  upper_step 7 19 574 215 6
    (by decide) prime_7 upper_7_574 lower_7_30

theorem lower_6_24 : Lower (oddPrimorial 6) 24 5 :=
  lower_base 24 5 wheel_lower_24

theorem lower_7_24 : Lower (oddPrimorial 7) 24 3 :=
  lower_step 6 17 24 5 2
    (by decide) prime_6 lower_6_24 upper_6_2

theorem lower_8_24 : Lower (oddPrimorial 8) 24 1 :=
  lower_step 7 19 24 3 2
    (by decide) prime_7 lower_7_24 upper_7_2

theorem upper_9_574 : Upper (oddPrimorial 9) 574 208 :=
  upper_step 8 23 574 209 1
    (by decide) prime_8 upper_8_574 lower_8_24

theorem lower_9_19 : Lower (oddPrimorial 9) 19 0 :=
  lower_trivial _ _

theorem upper_10_574 : Upper (oddPrimorial 10) 574 208 :=
  upper_step 9 29 574 208 0
    (by decide) prime_9 upper_9_574 lower_9_19

theorem upper_11_574 : Upper (oddPrimorial 11) 574 208 :=
  upper_step 10 31 574 208 0
    (by decide) prime_10 upper_10_574 lower_10_18

theorem upper_12_574 : Upper (oddPrimorial 12) 574 208 :=
  upper_step 11 37 574 208 0
    (by decide) prime_11 upper_11_574 lower_11_15

theorem upper_13_574 : Upper (oddPrimorial 13) 574 208 :=
  upper_step 12 41 574 208 0
    (by decide) prime_12 upper_12_574 lower_12_14

theorem upper_14_574 : Upper (oddPrimorial 14) 574 208 :=
  upper_step 13 43 574 208 0
    (by decide) prime_13 upper_13_574 lower_13_13

theorem upper_15_574 : Upper (oddPrimorial 15) 574 208 :=
  upper_step 14 47 574 208 0
    (by decide) prime_14 upper_14_574 lower_14_12

theorem upper_16_574 : Upper (oddPrimorial 16) 574 208 :=
  upper_step 15 53 574 208 0
    (by decide) prime_15 upper_15_574 lower_15_10

theorem upper_17_574 : Upper (oddPrimorial 17) 574 208 :=
  upper_step 16 59 574 208 0
    (by decide) prime_16 upper_16_574 lower_16_9

theorem upper_18_574 : Upper (oddPrimorial 18) 574 208 :=
  upper_step 17 61 574 208 0
    (by decide) prime_17 upper_17_574 lower_17_9

theorem upper_19_574 : Upper (oddPrimorial 19) 574 208 :=
  upper_step 18 67 574 208 0
    (by decide) prime_18 upper_18_574 lower_18_8

theorem upper_20_574 : Upper (oddPrimorial 20) 574 208 :=
  upper_step 19 71 574 208 0
    (by decide) prime_19 upper_19_574 lower_19_8

theorem upper_21_574 : Upper (oddPrimorial 21) 574 208 :=
  upper_step 20 73 574 208 0
    (by decide) prime_20 upper_20_574 lower_20_7

theorem upper_22_574 : Upper (oddPrimorial 22) 574 208 :=
  upper_step 21 79 574 208 0
    (by decide) prime_21 upper_21_574 lower_21_7

theorem lower_22_6 : Lower (oddPrimorial 22) 6 0 :=
  lower_trivial _ _

theorem upper_23_574 : Upper (oddPrimorial 23) 574 208 :=
  upper_step 22 83 574 208 0
    (by decide) prime_22 upper_22_574 lower_22_6

theorem upper_24_574 : Upper (oddPrimorial 24) 574 208 :=
  upper_step 23 89 574 208 0
    (by decide) prime_23 upper_23_574 lower_23_6

theorem upper_25_574 : Upper (oddPrimorial 25) 574 208 :=
  upper_step 24 97 574 208 0
    (by decide) prime_24 upper_24_574 lower_24_5

theorem upper_26_574 : Upper (oddPrimorial 26) 574 208 :=
  upper_step 25 101 574 208 0
    (by decide) prime_25 upper_25_574 lower_25_5

theorem upper_27_574 : Upper (oddPrimorial 27) 574 208 :=
  upper_step 26 103 574 208 0
    (by decide) prime_26 upper_26_574 lower_26_5

theorem upper_28_574 : Upper (oddPrimorial 28) 574 208 :=
  upper_step 27 107 574 208 0
    (by decide) prime_27 upper_27_574 lower_27_5

theorem upper_29_574 : Upper (oddPrimorial 29) 574 208 :=
  upper_step 28 109 574 208 0
    (by decide) prime_28 upper_28_574 lower_28_5

theorem upper_30_574 : Upper (oddPrimorial 30) 574 208 :=
  upper_step 29 113 574 208 0
    (by decide) prime_29 upper_29_574 lower_29_5

theorem upper_31_574 : Upper (oddPrimorial 31) 574 208 :=
  upper_step 30 127 574 208 0
    (by decide) prime_30 upper_30_574 lower_30_4

theorem upper_32_574 : Upper (oddPrimorial 32) 574 208 :=
  upper_step 31 131 574 208 0
    (by decide) prime_31 upper_31_574 lower_31_4

theorem upper_33_574 : Upper (oddPrimorial 33) 574 208 :=
  upper_step 32 137 574 208 0
    (by decide) prime_32 upper_32_574 lower_32_4

theorem upper_34_574 : Upper (oddPrimorial 34) 574 208 :=
  upper_step 33 139 574 208 0
    (by decide) prime_33 upper_33_574 lower_33_4

theorem lower_34_3 : Lower (oddPrimorial 34) 3 0 :=
  lower_trivial _ _

theorem upper_35_574 : Upper (oddPrimorial 35) 574 208 :=
  upper_step 34 149 574 208 0
    (by decide) prime_34 upper_34_574 lower_34_3

theorem lower_36_86553 : Lower (oddPrimorial 36) 86553 16691 :=
  lower_step 35 151 86553 16899 208
    (by decide) prime_35 lower_35_86553 upper_35_574

theorem upper_6_552 : Upper (oddPrimorial 6) 552 217 :=
  upper_base 552 217 wheel_upper_552

theorem upper_7_552 : Upper (oddPrimorial 7) 552 208 :=
  upper_step 6 17 552 217 9
    (by decide) prime_6 upper_6_552 lower_6_32

theorem upper_8_552 : Upper (oddPrimorial 8) 552 202 :=
  upper_step 7 19 552 208 6
    (by decide) prime_7 upper_7_552 lower_7_29

theorem upper_9_552 : Upper (oddPrimorial 9) 552 201 :=
  upper_step 8 23 552 202 1
    (by decide) prime_8 upper_8_552 lower_8_24

theorem upper_10_552 : Upper (oddPrimorial 10) 552 201 :=
  upper_step 9 29 552 201 0
    (by decide) prime_9 upper_9_552 lower_9_19

theorem lower_10_17 : Lower (oddPrimorial 10) 17 0 :=
  lower_trivial _ _

theorem upper_11_552 : Upper (oddPrimorial 11) 552 201 :=
  upper_step 10 31 552 201 0
    (by decide) prime_10 upper_10_552 lower_10_17

theorem lower_11_14 : Lower (oddPrimorial 11) 14 0 :=
  lower_trivial _ _

theorem upper_12_552 : Upper (oddPrimorial 12) 552 201 :=
  upper_step 11 37 552 201 0
    (by decide) prime_11 upper_11_552 lower_11_14

theorem lower_12_13 : Lower (oddPrimorial 12) 13 0 :=
  lower_trivial _ _

theorem upper_13_552 : Upper (oddPrimorial 13) 552 201 :=
  upper_step 12 41 552 201 0
    (by decide) prime_12 upper_12_552 lower_12_13

theorem lower_13_12 : Lower (oddPrimorial 13) 12 0 :=
  lower_trivial _ _

theorem upper_14_552 : Upper (oddPrimorial 14) 552 201 :=
  upper_step 13 43 552 201 0
    (by decide) prime_13 upper_13_552 lower_13_12

theorem lower_14_11 : Lower (oddPrimorial 14) 11 0 :=
  lower_trivial _ _

theorem upper_15_552 : Upper (oddPrimorial 15) 552 201 :=
  upper_step 14 47 552 201 0
    (by decide) prime_14 upper_14_552 lower_14_11

theorem upper_16_552 : Upper (oddPrimorial 16) 552 201 :=
  upper_step 15 53 552 201 0
    (by decide) prime_15 upper_15_552 lower_15_10

theorem upper_17_552 : Upper (oddPrimorial 17) 552 201 :=
  upper_step 16 59 552 201 0
    (by decide) prime_16 upper_16_552 lower_16_9

theorem upper_18_552 : Upper (oddPrimorial 18) 552 201 :=
  upper_step 17 61 552 201 0
    (by decide) prime_17 upper_17_552 lower_17_9

theorem upper_19_552 : Upper (oddPrimorial 19) 552 201 :=
  upper_step 18 67 552 201 0
    (by decide) prime_18 upper_18_552 lower_18_8

theorem lower_19_7 : Lower (oddPrimorial 19) 7 0 :=
  lower_trivial _ _

theorem upper_20_552 : Upper (oddPrimorial 20) 552 201 :=
  upper_step 19 71 552 201 0
    (by decide) prime_19 upper_19_552 lower_19_7

theorem upper_21_552 : Upper (oddPrimorial 21) 552 201 :=
  upper_step 20 73 552 201 0
    (by decide) prime_20 upper_20_552 lower_20_7

theorem lower_21_6 : Lower (oddPrimorial 21) 6 0 :=
  lower_trivial _ _

theorem upper_22_552 : Upper (oddPrimorial 22) 552 201 :=
  upper_step 21 79 552 201 0
    (by decide) prime_21 upper_21_552 lower_21_6

theorem upper_23_552 : Upper (oddPrimorial 23) 552 201 :=
  upper_step 22 83 552 201 0
    (by decide) prime_22 upper_22_552 lower_22_6

theorem upper_24_552 : Upper (oddPrimorial 24) 552 201 :=
  upper_step 23 89 552 201 0
    (by decide) prime_23 upper_23_552 lower_23_6

theorem upper_25_552 : Upper (oddPrimorial 25) 552 201 :=
  upper_step 24 97 552 201 0
    (by decide) prime_24 upper_24_552 lower_24_5

theorem upper_26_552 : Upper (oddPrimorial 26) 552 201 :=
  upper_step 25 101 552 201 0
    (by decide) prime_25 upper_25_552 lower_25_5

theorem upper_27_552 : Upper (oddPrimorial 27) 552 201 :=
  upper_step 26 103 552 201 0
    (by decide) prime_26 upper_26_552 lower_26_5

theorem upper_28_552 : Upper (oddPrimorial 28) 552 201 :=
  upper_step 27 107 552 201 0
    (by decide) prime_27 upper_27_552 lower_27_5

theorem upper_29_552 : Upper (oddPrimorial 29) 552 201 :=
  upper_step 28 109 552 201 0
    (by decide) prime_28 upper_28_552 lower_28_5

theorem lower_29_4 : Lower (oddPrimorial 29) 4 0 :=
  lower_trivial _ _

theorem upper_30_552 : Upper (oddPrimorial 30) 552 201 :=
  upper_step 29 113 552 201 0
    (by decide) prime_29 upper_29_552 lower_29_4

theorem upper_31_552 : Upper (oddPrimorial 31) 552 201 :=
  upper_step 30 127 552 201 0
    (by decide) prime_30 upper_30_552 lower_30_4

theorem upper_32_552 : Upper (oddPrimorial 32) 552 201 :=
  upper_step 31 131 552 201 0
    (by decide) prime_31 upper_31_552 lower_31_4

theorem upper_33_552 : Upper (oddPrimorial 33) 552 201 :=
  upper_step 32 137 552 201 0
    (by decide) prime_32 upper_32_552 lower_32_4

theorem lower_33_3 : Lower (oddPrimorial 33) 3 0 :=
  lower_trivial _ _

theorem upper_34_552 : Upper (oddPrimorial 34) 552 201 :=
  upper_step 33 139 552 201 0
    (by decide) prime_33 upper_33_552 lower_33_3

theorem upper_35_552 : Upper (oddPrimorial 35) 552 201 :=
  upper_step 34 149 552 201 0
    (by decide) prime_34 upper_34_552 lower_34_3

theorem lower_35_3 : Lower (oddPrimorial 35) 3 0 :=
  lower_trivial _ _

theorem upper_36_552 : Upper (oddPrimorial 36) 552 201 :=
  upper_step 35 151 552 201 0
    (by decide) prime_35 upper_35_552 lower_35_3

theorem lower_37_86553 : Lower (oddPrimorial 37) 86553 16490 :=
  lower_step 36 157 86553 16691 201
    (by decide) prime_36 lower_36_86553 upper_36_552

theorem upper_6_531 : Upper (oddPrimorial 6) 531 209 :=
  upper_base 531 209 wheel_upper_531

theorem lower_6_31 : Lower (oddPrimorial 6) 31 8 :=
  lower_base 31 8 wheel_lower_31

theorem upper_7_531 : Upper (oddPrimorial 7) 531 201 :=
  upper_step 6 17 531 209 8
    (by decide) prime_6 upper_6_531 lower_6_31

theorem upper_8_531 : Upper (oddPrimorial 8) 531 196 :=
  upper_step 7 19 531 201 5
    (by decide) prime_7 upper_7_531 lower_7_27

theorem lower_6_23 : Lower (oddPrimorial 6) 23 5 :=
  lower_base 23 5 wheel_lower_23

theorem lower_7_23 : Lower (oddPrimorial 7) 23 3 :=
  lower_step 6 17 23 5 2
    (by decide) prime_6 lower_6_23 upper_6_2

theorem lower_8_23 : Lower (oddPrimorial 8) 23 1 :=
  lower_step 7 19 23 3 2
    (by decide) prime_7 lower_7_23 upper_7_2

theorem upper_9_531 : Upper (oddPrimorial 9) 531 195 :=
  upper_step 8 23 531 196 1
    (by decide) prime_8 upper_8_531 lower_8_23

theorem lower_9_18 : Lower (oddPrimorial 9) 18 0 :=
  lower_trivial _ _

theorem upper_10_531 : Upper (oddPrimorial 10) 531 195 :=
  upper_step 9 29 531 195 0
    (by decide) prime_9 upper_9_531 lower_9_18

theorem upper_11_531 : Upper (oddPrimorial 11) 531 195 :=
  upper_step 10 31 531 195 0
    (by decide) prime_10 upper_10_531 lower_10_17

theorem upper_12_531 : Upper (oddPrimorial 12) 531 195 :=
  upper_step 11 37 531 195 0
    (by decide) prime_11 upper_11_531 lower_11_14

theorem lower_12_12 : Lower (oddPrimorial 12) 12 0 :=
  lower_trivial _ _

theorem upper_13_531 : Upper (oddPrimorial 13) 531 195 :=
  upper_step 12 41 531 195 0
    (by decide) prime_12 upper_12_531 lower_12_12

theorem upper_14_531 : Upper (oddPrimorial 14) 531 195 :=
  upper_step 13 43 531 195 0
    (by decide) prime_13 upper_13_531 lower_13_12

theorem upper_15_531 : Upper (oddPrimorial 15) 531 195 :=
  upper_step 14 47 531 195 0
    (by decide) prime_14 upper_14_531 lower_14_11

theorem upper_16_531 : Upper (oddPrimorial 16) 531 195 :=
  upper_step 15 53 531 195 0
    (by decide) prime_15 upper_15_531 lower_15_10

theorem upper_17_531 : Upper (oddPrimorial 17) 531 195 :=
  upper_step 16 59 531 195 0
    (by decide) prime_16 upper_16_531 lower_16_9

theorem lower_17_8 : Lower (oddPrimorial 17) 8 0 :=
  lower_trivial _ _

theorem upper_18_531 : Upper (oddPrimorial 18) 531 195 :=
  upper_step 17 61 531 195 0
    (by decide) prime_17 upper_17_531 lower_17_8

theorem lower_18_7 : Lower (oddPrimorial 18) 7 0 :=
  lower_trivial _ _

theorem upper_19_531 : Upper (oddPrimorial 19) 531 195 :=
  upper_step 18 67 531 195 0
    (by decide) prime_18 upper_18_531 lower_18_7

theorem upper_20_531 : Upper (oddPrimorial 20) 531 195 :=
  upper_step 19 71 531 195 0
    (by decide) prime_19 upper_19_531 lower_19_7

theorem upper_21_531 : Upper (oddPrimorial 21) 531 195 :=
  upper_step 20 73 531 195 0
    (by decide) prime_20 upper_20_531 lower_20_7

theorem upper_22_531 : Upper (oddPrimorial 22) 531 195 :=
  upper_step 21 79 531 195 0
    (by decide) prime_21 upper_21_531 lower_21_6

theorem upper_23_531 : Upper (oddPrimorial 23) 531 195 :=
  upper_step 22 83 531 195 0
    (by decide) prime_22 upper_22_531 lower_22_6

theorem lower_23_5 : Lower (oddPrimorial 23) 5 0 :=
  lower_trivial _ _

theorem upper_24_531 : Upper (oddPrimorial 24) 531 195 :=
  upper_step 23 89 531 195 0
    (by decide) prime_23 upper_23_531 lower_23_5

theorem upper_25_531 : Upper (oddPrimorial 25) 531 195 :=
  upper_step 24 97 531 195 0
    (by decide) prime_24 upper_24_531 lower_24_5

theorem upper_26_531 : Upper (oddPrimorial 26) 531 195 :=
  upper_step 25 101 531 195 0
    (by decide) prime_25 upper_25_531 lower_25_5

theorem upper_27_531 : Upper (oddPrimorial 27) 531 195 :=
  upper_step 26 103 531 195 0
    (by decide) prime_26 upper_26_531 lower_26_5

end JacobsthalH434
