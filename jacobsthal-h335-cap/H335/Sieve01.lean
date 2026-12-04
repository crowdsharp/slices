import H335.Sieve00


namespace JacobsthalH335
open JacobsthalFormal

theorem upper_17_646 : Upper (oddPrimorial 17) 646 231 :=
  upper_step 16 59 646 231 0
    (by decide) prime_16 upper_16_646 lower_16_10

theorem lower_17_10 : Lower (oddPrimorial 17) 10 0 :=
  lower_trivial _ _

theorem upper_18_646 : Upper (oddPrimorial 18) 646 231 :=
  upper_step 17 61 646 231 0
    (by decide) prime_17 upper_17_646 lower_17_10

theorem lower_18_9 : Lower (oddPrimorial 18) 9 0 :=
  lower_trivial _ _

theorem upper_19_646 : Upper (oddPrimorial 19) 646 231 :=
  upper_step 18 67 646 231 0
    (by decide) prime_18 upper_18_646 lower_18_9

theorem lower_20_45831 : Lower (oddPrimorial 20) 45831 11100 :=
  lower_step 19 71 45831 11331 231
    (by decide) prime_19 lower_19_45831 upper_19_646

theorem upper_6_628 : Upper (oddPrimorial 6) 628 246 :=
  upper_base 628 246 wheel_upper_628

theorem upper_7_628 : Upper (oddPrimorial 7) 628 235 :=
  upper_step 6 17 628 246 11
    (by decide) prime_6 upper_6_628 lower_6_36

theorem upper_8_628 : Upper (oddPrimorial 8) 628 227 :=
  upper_step 7 19 628 235 8
    (by decide) prime_7 upper_7_628 lower_7_33

theorem lower_6_27 : Lower (oddPrimorial 6) 27 7 :=
  lower_base 27 7 wheel_lower_27

theorem lower_7_27 : Lower (oddPrimorial 7) 27 5 :=
  lower_step 6 17 27 7 2
    (by decide) prime_6 lower_6_27 upper_6_2

theorem lower_8_27 : Lower (oddPrimorial 8) 27 3 :=
  lower_step 7 19 27 5 2
    (by decide) prime_7 lower_7_27 upper_7_2

theorem upper_9_628 : Upper (oddPrimorial 9) 628 224 :=
  upper_step 8 23 628 227 3
    (by decide) prime_8 upper_8_628 lower_8_27

theorem lower_9_21 : Lower (oddPrimorial 9) 21 0 :=
  lower_trivial _ _

theorem upper_10_628 : Upper (oddPrimorial 10) 628 224 :=
  upper_step 9 29 628 224 0
    (by decide) prime_9 upper_9_628 lower_9_21

theorem upper_11_628 : Upper (oddPrimorial 11) 628 224 :=
  upper_step 10 31 628 224 0
    (by decide) prime_10 upper_10_628 lower_10_20

theorem lower_11_16 : Lower (oddPrimorial 11) 16 0 :=
  lower_trivial _ _

theorem upper_12_628 : Upper (oddPrimorial 12) 628 224 :=
  upper_step 11 37 628 224 0
    (by decide) prime_11 upper_11_628 lower_11_16

theorem upper_13_628 : Upper (oddPrimorial 13) 628 224 :=
  upper_step 12 41 628 224 0
    (by decide) prime_12 upper_12_628 lower_12_15

theorem lower_13_14 : Lower (oddPrimorial 13) 14 0 :=
  lower_trivial _ _

theorem upper_14_628 : Upper (oddPrimorial 14) 628 224 :=
  upper_step 13 43 628 224 0
    (by decide) prime_13 upper_13_628 lower_13_14

theorem upper_15_628 : Upper (oddPrimorial 15) 628 224 :=
  upper_step 14 47 628 224 0
    (by decide) prime_14 upper_14_628 lower_14_13

theorem lower_15_11 : Lower (oddPrimorial 15) 11 0 :=
  lower_trivial _ _

theorem upper_16_628 : Upper (oddPrimorial 16) 628 224 :=
  upper_step 15 53 628 224 0
    (by decide) prime_15 upper_15_628 lower_15_11

theorem upper_17_628 : Upper (oddPrimorial 17) 628 224 :=
  upper_step 16 59 628 224 0
    (by decide) prime_16 upper_16_628 lower_16_10

theorem upper_18_628 : Upper (oddPrimorial 18) 628 224 :=
  upper_step 17 61 628 224 0
    (by decide) prime_17 upper_17_628 lower_17_10

theorem upper_19_628 : Upper (oddPrimorial 19) 628 224 :=
  upper_step 18 67 628 224 0
    (by decide) prime_18 upper_18_628 lower_18_9

theorem lower_19_8 : Lower (oddPrimorial 19) 8 0 :=
  lower_trivial _ _

theorem upper_20_628 : Upper (oddPrimorial 20) 628 224 :=
  upper_step 19 71 628 224 0
    (by decide) prime_19 upper_19_628 lower_19_8

theorem lower_21_45831 : Lower (oddPrimorial 21) 45831 10876 :=
  lower_step 20 73 45831 11100 224
    (by decide) prime_20 lower_20_45831 upper_20_628

theorem upper_6_581 : Upper (oddPrimorial 6) 581 228 :=
  upper_base 581 228 wheel_upper_581

theorem upper_7_581 : Upper (oddPrimorial 7) 581 218 :=
  upper_step 6 17 581 228 10
    (by decide) prime_6 upper_6_581 lower_6_34

theorem lower_6_30 : Lower (oddPrimorial 6) 30 8 :=
  lower_base 30 8 wheel_lower_30

theorem lower_7_30 : Lower (oddPrimorial 7) 30 6 :=
  lower_step 6 17 30 8 2
    (by decide) prime_6 lower_6_30 upper_6_2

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

theorem lower_22_45831 : Lower (oddPrimorial 22) 45831 10666 :=
  lower_step 21 79 45831 10876 210
    (by decide) prime_21 lower_21_45831 upper_21_581

theorem upper_6_553 : Upper (oddPrimorial 6) 553 217 :=
  upper_base 553 217 wheel_upper_553

theorem upper_7_553 : Upper (oddPrimorial 7) 553 208 :=
  upper_step 6 17 553 217 9
    (by decide) prime_6 upper_6_553 lower_6_32

theorem upper_8_553 : Upper (oddPrimorial 8) 553 202 :=
  upper_step 7 19 553 208 6
    (by decide) prime_7 upper_7_553 lower_7_29

theorem lower_6_24 : Lower (oddPrimorial 6) 24 5 :=
  lower_base 24 5 wheel_lower_24

theorem lower_7_24 : Lower (oddPrimorial 7) 24 3 :=
  lower_step 6 17 24 5 2
    (by decide) prime_6 lower_6_24 upper_6_2

theorem lower_8_24 : Lower (oddPrimorial 8) 24 1 :=
  lower_step 7 19 24 3 2
    (by decide) prime_7 lower_7_24 upper_7_2

theorem upper_9_553 : Upper (oddPrimorial 9) 553 201 :=
  upper_step 8 23 553 202 1
    (by decide) prime_8 upper_8_553 lower_8_24

theorem lower_9_19 : Lower (oddPrimorial 9) 19 0 :=
  lower_trivial _ _

theorem upper_10_553 : Upper (oddPrimorial 10) 553 201 :=
  upper_step 9 29 553 201 0
    (by decide) prime_9 upper_9_553 lower_9_19

theorem lower_10_17 : Lower (oddPrimorial 10) 17 0 :=
  lower_trivial _ _

theorem upper_11_553 : Upper (oddPrimorial 11) 553 201 :=
  upper_step 10 31 553 201 0
    (by decide) prime_10 upper_10_553 lower_10_17

theorem lower_11_14 : Lower (oddPrimorial 11) 14 0 :=
  lower_trivial _ _

theorem upper_12_553 : Upper (oddPrimorial 12) 553 201 :=
  upper_step 11 37 553 201 0
    (by decide) prime_11 upper_11_553 lower_11_14

theorem lower_12_13 : Lower (oddPrimorial 12) 13 0 :=
  lower_trivial _ _

theorem upper_13_553 : Upper (oddPrimorial 13) 553 201 :=
  upper_step 12 41 553 201 0
    (by decide) prime_12 upper_12_553 lower_12_13

theorem lower_13_12 : Lower (oddPrimorial 13) 12 0 :=
  lower_trivial _ _

theorem upper_14_553 : Upper (oddPrimorial 14) 553 201 :=
  upper_step 13 43 553 201 0
    (by decide) prime_13 upper_13_553 lower_13_12

theorem lower_14_11 : Lower (oddPrimorial 14) 11 0 :=
  lower_trivial _ _

theorem upper_15_553 : Upper (oddPrimorial 15) 553 201 :=
  upper_step 14 47 553 201 0
    (by decide) prime_14 upper_14_553 lower_14_11

theorem upper_16_553 : Upper (oddPrimorial 16) 553 201 :=
  upper_step 15 53 553 201 0
    (by decide) prime_15 upper_15_553 lower_15_10

theorem upper_17_553 : Upper (oddPrimorial 17) 553 201 :=
  upper_step 16 59 553 201 0
    (by decide) prime_16 upper_16_553 lower_16_9

theorem upper_18_553 : Upper (oddPrimorial 18) 553 201 :=
  upper_step 17 61 553 201 0
    (by decide) prime_17 upper_17_553 lower_17_9

theorem upper_19_553 : Upper (oddPrimorial 19) 553 201 :=
  upper_step 18 67 553 201 0
    (by decide) prime_18 upper_18_553 lower_18_8

theorem lower_19_7 : Lower (oddPrimorial 19) 7 0 :=
  lower_trivial _ _

theorem upper_20_553 : Upper (oddPrimorial 20) 553 201 :=
  upper_step 19 71 553 201 0
    (by decide) prime_19 upper_19_553 lower_19_7

theorem upper_21_553 : Upper (oddPrimorial 21) 553 201 :=
  upper_step 20 73 553 201 0
    (by decide) prime_20 upper_20_553 lower_20_7

theorem lower_21_7 : Lower (oddPrimorial 21) 7 0 :=
  lower_trivial _ _

theorem upper_22_553 : Upper (oddPrimorial 22) 553 201 :=
  upper_step 21 79 553 201 0
    (by decide) prime_21 upper_21_553 lower_21_7

theorem lower_23_45831 : Lower (oddPrimorial 23) 45831 10465 :=
  lower_step 22 83 45831 10666 201
    (by decide) prime_22 lower_22_45831 upper_22_553

theorem upper_6_515 : Upper (oddPrimorial 6) 515 203 :=
  upper_base 515 203 wheel_upper_515

theorem upper_7_515 : Upper (oddPrimorial 7) 515 195 :=
  upper_step 6 17 515 203 8
    (by decide) prime_6 upper_6_515 lower_6_30

theorem upper_8_515 : Upper (oddPrimorial 8) 515 190 :=
  upper_step 7 19 515 195 5
    (by decide) prime_7 upper_7_515 lower_7_27

theorem lower_6_22 : Lower (oddPrimorial 6) 22 5 :=
  lower_base 22 5 wheel_lower_22

theorem lower_7_22 : Lower (oddPrimorial 7) 22 3 :=
  lower_step 6 17 22 5 2
    (by decide) prime_6 lower_6_22 upper_6_2

theorem lower_8_22 : Lower (oddPrimorial 8) 22 1 :=
  lower_step 7 19 22 3 2
    (by decide) prime_7 lower_7_22 upper_7_2

theorem upper_9_515 : Upper (oddPrimorial 9) 515 189 :=
  upper_step 8 23 515 190 1
    (by decide) prime_8 upper_8_515 lower_8_22

theorem lower_9_17 : Lower (oddPrimorial 9) 17 0 :=
  lower_trivial _ _

theorem upper_10_515 : Upper (oddPrimorial 10) 515 189 :=
  upper_step 9 29 515 189 0
    (by decide) prime_9 upper_9_515 lower_9_17

theorem lower_10_16 : Lower (oddPrimorial 10) 16 0 :=
  lower_trivial _ _

theorem upper_11_515 : Upper (oddPrimorial 11) 515 189 :=
  upper_step 10 31 515 189 0
    (by decide) prime_10 upper_10_515 lower_10_16

theorem lower_11_13 : Lower (oddPrimorial 11) 13 0 :=
  lower_trivial _ _

theorem upper_12_515 : Upper (oddPrimorial 12) 515 189 :=
  upper_step 11 37 515 189 0
    (by decide) prime_11 upper_11_515 lower_11_13

theorem lower_12_12 : Lower (oddPrimorial 12) 12 0 :=
  lower_trivial _ _

theorem upper_13_515 : Upper (oddPrimorial 13) 515 189 :=
  upper_step 12 41 515 189 0
    (by decide) prime_12 upper_12_515 lower_12_12

theorem lower_13_11 : Lower (oddPrimorial 13) 11 0 :=
  lower_trivial _ _

theorem upper_14_515 : Upper (oddPrimorial 14) 515 189 :=
  upper_step 13 43 515 189 0
    (by decide) prime_13 upper_13_515 lower_13_11

theorem lower_14_10 : Lower (oddPrimorial 14) 10 0 :=
  lower_trivial _ _

theorem upper_15_515 : Upper (oddPrimorial 15) 515 189 :=
  upper_step 14 47 515 189 0
    (by decide) prime_14 upper_14_515 lower_14_10

theorem lower_15_9 : Lower (oddPrimorial 15) 9 0 :=
  lower_trivial _ _

theorem upper_16_515 : Upper (oddPrimorial 16) 515 189 :=
  upper_step 15 53 515 189 0
    (by decide) prime_15 upper_15_515 lower_15_9

theorem lower_16_8 : Lower (oddPrimorial 16) 8 0 :=
  lower_trivial _ _

theorem upper_17_515 : Upper (oddPrimorial 17) 515 189 :=
  upper_step 16 59 515 189 0
    (by decide) prime_16 upper_16_515 lower_16_8

theorem lower_17_8 : Lower (oddPrimorial 17) 8 0 :=
  lower_trivial _ _

theorem upper_18_515 : Upper (oddPrimorial 18) 515 189 :=
  upper_step 17 61 515 189 0
    (by decide) prime_17 upper_17_515 lower_17_8

theorem lower_18_7 : Lower (oddPrimorial 18) 7 0 :=
  lower_trivial _ _

theorem upper_19_515 : Upper (oddPrimorial 19) 515 189 :=
  upper_step 18 67 515 189 0
    (by decide) prime_18 upper_18_515 lower_18_7

theorem upper_20_515 : Upper (oddPrimorial 20) 515 189 :=
  upper_step 19 71 515 189 0
    (by decide) prime_19 upper_19_515 lower_19_7

theorem upper_21_515 : Upper (oddPrimorial 21) 515 189 :=
  upper_step 20 73 515 189 0
    (by decide) prime_20 upper_20_515 lower_20_7

theorem lower_21_6 : Lower (oddPrimorial 21) 6 0 :=
  lower_trivial _ _

theorem upper_22_515 : Upper (oddPrimorial 22) 515 189 :=
  upper_step 21 79 515 189 0
    (by decide) prime_21 upper_21_515 lower_21_6

theorem lower_22_6 : Lower (oddPrimorial 22) 6 0 :=
  lower_trivial _ _

theorem upper_23_515 : Upper (oddPrimorial 23) 515 189 :=
  upper_step 22 83 515 189 0
    (by decide) prime_22 upper_22_515 lower_22_6

theorem lower_24_45831 : Lower (oddPrimorial 24) 45831 10276 :=
  lower_step 23 89 45831 10465 189
    (by decide) prime_23 lower_23_45831 upper_23_515

theorem upper_6_473 : Upper (oddPrimorial 6) 473 186 :=
  upper_base 473 186 wheel_upper_473

theorem upper_7_473 : Upper (oddPrimorial 7) 473 179 :=
  upper_step 6 17 473 186 7
    (by decide) prime_6 upper_6_473 lower_6_27

theorem upper_8_473 : Upper (oddPrimorial 8) 473 176 :=
  upper_step 7 19 473 179 3
    (by decide) prime_7 upper_7_473 lower_7_24

theorem lower_8_20 : Lower (oddPrimorial 8) 20 0 :=
  lower_trivial _ _

theorem upper_9_473 : Upper (oddPrimorial 9) 473 176 :=
  upper_step 8 23 473 176 0
    (by decide) prime_8 upper_8_473 lower_8_20

theorem lower_9_16 : Lower (oddPrimorial 9) 16 0 :=
  lower_trivial _ _

theorem upper_10_473 : Upper (oddPrimorial 10) 473 176 :=
  upper_step 9 29 473 176 0
    (by decide) prime_9 upper_9_473 lower_9_16

theorem lower_10_15 : Lower (oddPrimorial 10) 15 0 :=
  lower_trivial _ _

theorem upper_11_473 : Upper (oddPrimorial 11) 473 176 :=
  upper_step 10 31 473 176 0
    (by decide) prime_10 upper_10_473 lower_10_15

theorem lower_11_12 : Lower (oddPrimorial 11) 12 0 :=
  lower_trivial _ _

theorem upper_12_473 : Upper (oddPrimorial 12) 473 176 :=
  upper_step 11 37 473 176 0
    (by decide) prime_11 upper_11_473 lower_11_12

theorem lower_12_11 : Lower (oddPrimorial 12) 11 0 :=
  lower_trivial _ _

theorem upper_13_473 : Upper (oddPrimorial 13) 473 176 :=
  upper_step 12 41 473 176 0
    (by decide) prime_12 upper_12_473 lower_12_11

theorem upper_14_473 : Upper (oddPrimorial 14) 473 176 :=
  upper_step 13 43 473 176 0
    (by decide) prime_13 upper_13_473 lower_13_11

theorem upper_15_473 : Upper (oddPrimorial 15) 473 176 :=
  upper_step 14 47 473 176 0
    (by decide) prime_14 upper_14_473 lower_14_10

theorem lower_15_8 : Lower (oddPrimorial 15) 8 0 :=
  lower_trivial _ _

theorem upper_16_473 : Upper (oddPrimorial 16) 473 176 :=
  upper_step 15 53 473 176 0
    (by decide) prime_15 upper_15_473 lower_15_8

theorem upper_17_473 : Upper (oddPrimorial 17) 473 176 :=
  upper_step 16 59 473 176 0
    (by decide) prime_16 upper_16_473 lower_16_8

theorem lower_17_7 : Lower (oddPrimorial 17) 7 0 :=
  lower_trivial _ _

theorem upper_18_473 : Upper (oddPrimorial 18) 473 176 :=
  upper_step 17 61 473 176 0
    (by decide) prime_17 upper_17_473 lower_17_7

theorem upper_19_473 : Upper (oddPrimorial 19) 473 176 :=
  upper_step 18 67 473 176 0
    (by decide) prime_18 upper_18_473 lower_18_7

theorem lower_19_6 : Lower (oddPrimorial 19) 6 0 :=
  lower_trivial _ _

theorem upper_20_473 : Upper (oddPrimorial 20) 473 176 :=
  upper_step 19 71 473 176 0
    (by decide) prime_19 upper_19_473 lower_19_6

theorem lower_20_6 : Lower (oddPrimorial 20) 6 0 :=
  lower_trivial _ _

theorem upper_21_473 : Upper (oddPrimorial 21) 473 176 :=
  upper_step 20 73 473 176 0
    (by decide) prime_20 upper_20_473 lower_20_6

theorem lower_21_5 : Lower (oddPrimorial 21) 5 0 :=
  lower_trivial _ _

theorem upper_22_473 : Upper (oddPrimorial 22) 473 176 :=
  upper_step 21 79 473 176 0
    (by decide) prime_21 upper_21_473 lower_21_5

theorem lower_22_5 : Lower (oddPrimorial 22) 5 0 :=
  lower_trivial _ _

theorem upper_23_473 : Upper (oddPrimorial 23) 473 176 :=
  upper_step 22 83 473 176 0
    (by decide) prime_22 upper_22_473 lower_22_5

theorem lower_23_5 : Lower (oddPrimorial 23) 5 0 :=
  lower_trivial _ _

theorem upper_24_473 : Upper (oddPrimorial 24) 473 176 :=
  upper_step 23 89 473 176 0
    (by decide) prime_23 upper_23_473 lower_23_5

theorem lower_25_45831 : Lower (oddPrimorial 25) 45831 10100 :=
  lower_step 24 97 45831 10276 176
    (by decide) prime_24 lower_24_45831 upper_24_473

theorem upper_6_454 : Upper (oddPrimorial 6) 454 179 :=
  upper_base 454 179 wheel_upper_454

theorem lower_6_26 : Lower (oddPrimorial 6) 26 6 :=
  lower_base 26 6 wheel_lower_26

theorem upper_7_454 : Upper (oddPrimorial 7) 454 173 :=
  upper_step 6 17 454 179 6
    (by decide) prime_6 upper_6_454 lower_6_26

theorem lower_6_23 : Lower (oddPrimorial 6) 23 5 :=
  lower_base 23 5 wheel_lower_23

theorem lower_7_23 : Lower (oddPrimorial 7) 23 3 :=
  lower_step 6 17 23 5 2
    (by decide) prime_6 lower_6_23 upper_6_2

theorem upper_8_454 : Upper (oddPrimorial 8) 454 170 :=
  upper_step 7 19 454 173 3
    (by decide) prime_7 upper_7_454 lower_7_23

theorem lower_8_19 : Lower (oddPrimorial 8) 19 0 :=
  lower_trivial _ _

theorem upper_9_454 : Upper (oddPrimorial 9) 454 170 :=
  upper_step 8 23 454 170 0
    (by decide) prime_8 upper_8_454 lower_8_19

theorem lower_9_15 : Lower (oddPrimorial 9) 15 0 :=
  lower_trivial _ _

theorem upper_10_454 : Upper (oddPrimorial 10) 454 170 :=
  upper_step 9 29 454 170 0
    (by decide) prime_9 upper_9_454 lower_9_15

theorem lower_10_14 : Lower (oddPrimorial 10) 14 0 :=
  lower_trivial _ _

theorem upper_11_454 : Upper (oddPrimorial 11) 454 170 :=
  upper_step 10 31 454 170 0
    (by decide) prime_10 upper_10_454 lower_10_14

theorem upper_12_454 : Upper (oddPrimorial 12) 454 170 :=
  upper_step 11 37 454 170 0
    (by decide) prime_11 upper_11_454 lower_11_12

theorem upper_13_454 : Upper (oddPrimorial 13) 454 170 :=
  upper_step 12 41 454 170 0
    (by decide) prime_12 upper_12_454 lower_12_11

theorem lower_13_10 : Lower (oddPrimorial 13) 10 0 :=
  lower_trivial _ _

theorem upper_14_454 : Upper (oddPrimorial 14) 454 170 :=
  upper_step 13 43 454 170 0
    (by decide) prime_13 upper_13_454 lower_13_10

theorem lower_14_9 : Lower (oddPrimorial 14) 9 0 :=
  lower_trivial _ _

theorem upper_15_454 : Upper (oddPrimorial 15) 454 170 :=
  upper_step 14 47 454 170 0
    (by decide) prime_14 upper_14_454 lower_14_9

theorem upper_16_454 : Upper (oddPrimorial 16) 454 170 :=
  upper_step 15 53 454 170 0
    (by decide) prime_15 upper_15_454 lower_15_8

theorem lower_16_7 : Lower (oddPrimorial 16) 7 0 :=
  lower_trivial _ _

theorem upper_17_454 : Upper (oddPrimorial 17) 454 170 :=
  upper_step 16 59 454 170 0
    (by decide) prime_16 upper_16_454 lower_16_7

theorem upper_18_454 : Upper (oddPrimorial 18) 454 170 :=
  upper_step 17 61 454 170 0
    (by decide) prime_17 upper_17_454 lower_17_7

theorem lower_18_6 : Lower (oddPrimorial 18) 6 0 :=
  lower_trivial _ _

theorem upper_19_454 : Upper (oddPrimorial 19) 454 170 :=
  upper_step 18 67 454 170 0
    (by decide) prime_18 upper_18_454 lower_18_6

theorem upper_20_454 : Upper (oddPrimorial 20) 454 170 :=
  upper_step 19 71 454 170 0
    (by decide) prime_19 upper_19_454 lower_19_6

theorem upper_21_454 : Upper (oddPrimorial 21) 454 170 :=
  upper_step 20 73 454 170 0
    (by decide) prime_20 upper_20_454 lower_20_6

theorem upper_22_454 : Upper (oddPrimorial 22) 454 170 :=
  upper_step 21 79 454 170 0
    (by decide) prime_21 upper_21_454 lower_21_5

theorem upper_23_454 : Upper (oddPrimorial 23) 454 170 :=
  upper_step 22 83 454 170 0
    (by decide) prime_22 upper_22_454 lower_22_5

theorem upper_24_454 : Upper (oddPrimorial 24) 454 170 :=
  upper_step 23 89 454 170 0
    (by decide) prime_23 upper_23_454 lower_23_5

theorem lower_24_4 : Lower (oddPrimorial 24) 4 0 :=
  lower_trivial _ _

theorem upper_25_454 : Upper (oddPrimorial 25) 454 170 :=
  upper_step 24 97 454 170 0
    (by decide) prime_24 upper_24_454 lower_24_4

theorem lower_26_45831 : Lower (oddPrimorial 26) 45831 9930 :=
  lower_step 25 101 45831 10100 170
    (by decide) prime_25 lower_25_45831 upper_25_454

theorem upper_6_445 : Upper (oddPrimorial 6) 445 175 :=
  upper_base 445 175 wheel_upper_445

theorem upper_7_445 : Upper (oddPrimorial 7) 445 169 :=
  upper_step 6 17 445 175 6
    (by decide) prime_6 upper_6_445 lower_6_26

theorem upper_8_445 : Upper (oddPrimorial 8) 445 166 :=
  upper_step 7 19 445 169 3
    (by decide) prime_7 upper_7_445 lower_7_23

theorem upper_9_445 : Upper (oddPrimorial 9) 445 166 :=
  upper_step 8 23 445 166 0
    (by decide) prime_8 upper_8_445 lower_8_19

theorem upper_10_445 : Upper (oddPrimorial 10) 445 166 :=
  upper_step 9 29 445 166 0
    (by decide) prime_9 upper_9_445 lower_9_15

theorem upper_11_445 : Upper (oddPrimorial 11) 445 166 :=
  upper_step 10 31 445 166 0
    (by decide) prime_10 upper_10_445 lower_10_14

theorem upper_12_445 : Upper (oddPrimorial 12) 445 166 :=
  upper_step 11 37 445 166 0
    (by decide) prime_11 upper_11_445 lower_11_12

theorem lower_12_10 : Lower (oddPrimorial 12) 10 0 :=
  lower_trivial _ _

theorem upper_13_445 : Upper (oddPrimorial 13) 445 166 :=
  upper_step 12 41 445 166 0
    (by decide) prime_12 upper_12_445 lower_12_10

theorem upper_14_445 : Upper (oddPrimorial 14) 445 166 :=
  upper_step 13 43 445 166 0
    (by decide) prime_13 upper_13_445 lower_13_10

theorem upper_15_445 : Upper (oddPrimorial 15) 445 166 :=
  upper_step 14 47 445 166 0
    (by decide) prime_14 upper_14_445 lower_14_9

theorem upper_16_445 : Upper (oddPrimorial 16) 445 166 :=
  upper_step 15 53 445 166 0
    (by decide) prime_15 upper_15_445 lower_15_8

theorem upper_17_445 : Upper (oddPrimorial 17) 445 166 :=
  upper_step 16 59 445 166 0
    (by decide) prime_16 upper_16_445 lower_16_7

theorem upper_18_445 : Upper (oddPrimorial 18) 445 166 :=
  upper_step 17 61 445 166 0
    (by decide) prime_17 upper_17_445 lower_17_7

theorem upper_19_445 : Upper (oddPrimorial 19) 445 166 :=
  upper_step 18 67 445 166 0
    (by decide) prime_18 upper_18_445 lower_18_6

theorem upper_20_445 : Upper (oddPrimorial 20) 445 166 :=
  upper_step 19 71 445 166 0
    (by decide) prime_19 upper_19_445 lower_19_6

theorem upper_21_445 : Upper (oddPrimorial 21) 445 166 :=
  upper_step 20 73 445 166 0
    (by decide) prime_20 upper_20_445 lower_20_6

theorem upper_22_445 : Upper (oddPrimorial 22) 445 166 :=
  upper_step 21 79 445 166 0
    (by decide) prime_21 upper_21_445 lower_21_5

theorem upper_23_445 : Upper (oddPrimorial 23) 445 166 :=
  upper_step 22 83 445 166 0
    (by decide) prime_22 upper_22_445 lower_22_5

theorem upper_24_445 : Upper (oddPrimorial 24) 445 166 :=
  upper_step 23 89 445 166 0
    (by decide) prime_23 upper_23_445 lower_23_5

theorem upper_25_445 : Upper (oddPrimorial 25) 445 166 :=
  upper_step 24 97 445 166 0
    (by decide) prime_24 upper_24_445 lower_24_4

theorem lower_25_4 : Lower (oddPrimorial 25) 4 0 :=
  lower_trivial _ _

theorem upper_26_445 : Upper (oddPrimorial 26) 445 166 :=
  upper_step 25 101 445 166 0
    (by decide) prime_25 upper_25_445 lower_25_4

theorem lower_27_45831 : Lower (oddPrimorial 27) 45831 9764 :=
  lower_step 26 103 45831 9930 166
    (by decide) prime_26 lower_26_45831 upper_26_445

theorem upper_6_429 : Upper (oddPrimorial 6) 429 168 :=
  upper_base 429 168 wheel_upper_429

theorem upper_7_429 : Upper (oddPrimorial 7) 429 162 :=
  upper_step 6 17 429 168 6
    (by decide) prime_6 upper_6_429 lower_6_25

theorem upper_8_429 : Upper (oddPrimorial 8) 429 159 :=
  upper_step 7 19 429 162 3
    (by decide) prime_7 upper_7_429 lower_7_22

theorem lower_8_18 : Lower (oddPrimorial 8) 18 0 :=
  lower_trivial _ _

theorem upper_9_429 : Upper (oddPrimorial 9) 429 159 :=
  upper_step 8 23 429 159 0
    (by decide) prime_8 upper_8_429 lower_8_18

theorem lower_9_14 : Lower (oddPrimorial 9) 14 0 :=
  lower_trivial _ _

theorem upper_10_429 : Upper (oddPrimorial 10) 429 159 :=
  upper_step 9 29 429 159 0
    (by decide) prime_9 upper_9_429 lower_9_14

theorem lower_10_13 : Lower (oddPrimorial 10) 13 0 :=
  lower_trivial _ _

theorem upper_11_429 : Upper (oddPrimorial 11) 429 159 :=
  upper_step 10 31 429 159 0
    (by decide) prime_10 upper_10_429 lower_10_13

theorem lower_11_11 : Lower (oddPrimorial 11) 11 0 :=
  lower_trivial _ _

theorem upper_12_429 : Upper (oddPrimorial 12) 429 159 :=
  upper_step 11 37 429 159 0
    (by decide) prime_11 upper_11_429 lower_11_11

theorem upper_13_429 : Upper (oddPrimorial 13) 429 159 :=
  upper_step 12 41 429 159 0
    (by decide) prime_12 upper_12_429 lower_12_10

theorem lower_13_9 : Lower (oddPrimorial 13) 9 0 :=
  lower_trivial _ _

theorem upper_14_429 : Upper (oddPrimorial 14) 429 159 :=
  upper_step 13 43 429 159 0
    (by decide) prime_13 upper_13_429 lower_13_9

theorem upper_15_429 : Upper (oddPrimorial 15) 429 159 :=
  upper_step 14 47 429 159 0
    (by decide) prime_14 upper_14_429 lower_14_9

theorem upper_16_429 : Upper (oddPrimorial 16) 429 159 :=
  upper_step 15 53 429 159 0
    (by decide) prime_15 upper_15_429 lower_15_8

theorem upper_17_429 : Upper (oddPrimorial 17) 429 159 :=
  upper_step 16 59 429 159 0
    (by decide) prime_16 upper_16_429 lower_16_7

theorem upper_18_429 : Upper (oddPrimorial 18) 429 159 :=
  upper_step 17 61 429 159 0
    (by decide) prime_17 upper_17_429 lower_17_7

theorem upper_19_429 : Upper (oddPrimorial 19) 429 159 :=
  upper_step 18 67 429 159 0
    (by decide) prime_18 upper_18_429 lower_18_6

theorem upper_20_429 : Upper (oddPrimorial 20) 429 159 :=
  upper_step 19 71 429 159 0
    (by decide) prime_19 upper_19_429 lower_19_6

theorem lower_20_5 : Lower (oddPrimorial 20) 5 0 :=
  lower_trivial _ _

theorem upper_21_429 : Upper (oddPrimorial 21) 429 159 :=
  upper_step 20 73 429 159 0
    (by decide) prime_20 upper_20_429 lower_20_5

theorem upper_22_429 : Upper (oddPrimorial 22) 429 159 :=
  upper_step 21 79 429 159 0
    (by decide) prime_21 upper_21_429 lower_21_5

theorem upper_23_429 : Upper (oddPrimorial 23) 429 159 :=
  upper_step 22 83 429 159 0
    (by decide) prime_22 upper_22_429 lower_22_5

theorem lower_23_4 : Lower (oddPrimorial 23) 4 0 :=
  lower_trivial _ _

theorem upper_24_429 : Upper (oddPrimorial 24) 429 159 :=
  upper_step 23 89 429 159 0
    (by decide) prime_23 upper_23_429 lower_23_4

theorem upper_25_429 : Upper (oddPrimorial 25) 429 159 :=
  upper_step 24 97 429 159 0
    (by decide) prime_24 upper_24_429 lower_24_4

theorem upper_26_429 : Upper (oddPrimorial 26) 429 159 :=
  upper_step 25 101 429 159 0
    (by decide) prime_25 upper_25_429 lower_25_4

theorem lower_26_4 : Lower (oddPrimorial 26) 4 0 :=
  lower_trivial _ _

theorem upper_27_429 : Upper (oddPrimorial 27) 429 159 :=
  upper_step 26 103 429 159 0
    (by decide) prime_26 upper_26_429 lower_26_4

theorem lower_28_45831 : Lower (oddPrimorial 28) 45831 9605 :=
  lower_step 27 107 45831 9764 159
    (by decide) prime_27 lower_27_45831 upper_27_429

theorem upper_6_421 : Upper (oddPrimorial 6) 421 165 :=
  upper_base 421 165 wheel_upper_421

theorem upper_7_421 : Upper (oddPrimorial 7) 421 160 :=
  upper_step 6 17 421 165 5
    (by decide) prime_6 upper_6_421 lower_6_24

theorem upper_8_421 : Upper (oddPrimorial 8) 421 157 :=
  upper_step 7 19 421 160 3
    (by decide) prime_7 upper_7_421 lower_7_22

theorem upper_9_421 : Upper (oddPrimorial 9) 421 157 :=
  upper_step 8 23 421 157 0
    (by decide) prime_8 upper_8_421 lower_8_18

theorem upper_10_421 : Upper (oddPrimorial 10) 421 157 :=
  upper_step 9 29 421 157 0
    (by decide) prime_9 upper_9_421 lower_9_14

end JacobsthalH335
