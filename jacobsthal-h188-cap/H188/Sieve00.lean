import H188.Rules
import H188.WheelCheck002
import H188.WheelCheck102
import H188.WheelCheck202
import H188.WheelCheck302


namespace JacobsthalH188
open JacobsthalFormal

theorem lower_6_12492 : Lower (oddPrimorial 6) 12492 4788 :=
  lower_base 12492 4788 wheel_lower_12492

theorem upper_6_735 : Upper (oddPrimorial 6) 735 287 :=
  upper_base 735 287 wheel_upper_735

theorem lower_7_12492 : Lower (oddPrimorial 7) 12492 4501 :=
  lower_step 6 17 12492 4788 287
    (by decide) prime_6 lower_6_12492 upper_6_735

theorem upper_6_658 : Upper (oddPrimorial 6) 658 257 :=
  upper_base 658 257 wheel_upper_658

theorem lower_6_38 : Lower (oddPrimorial 6) 38 11 :=
  lower_base 38 11 wheel_lower_38

theorem upper_7_658 : Upper (oddPrimorial 7) 658 246 :=
  upper_step 6 17 658 257 11
    (by decide) prime_6 upper_6_658 lower_6_38

theorem lower_8_12492 : Lower (oddPrimorial 8) 12492 4255 :=
  lower_step 7 19 12492 4501 246
    (by decide) prime_7 lower_7_12492 upper_7_658

theorem upper_6_544 : Upper (oddPrimorial 6) 544 214 :=
  upper_base 544 214 wheel_upper_544

theorem lower_6_32 : Lower (oddPrimorial 6) 32 9 :=
  lower_base 32 9 wheel_lower_32

theorem upper_7_544 : Upper (oddPrimorial 7) 544 205 :=
  upper_step 6 17 544 214 9
    (by decide) prime_6 upper_6_544 lower_6_32

theorem lower_6_28 : Lower (oddPrimorial 6) 28 7 :=
  lower_base 28 7 wheel_lower_28

theorem upper_6_2 : Upper (oddPrimorial 6) 2 2 :=
  upper_base 2 2 wheel_upper_2

theorem lower_7_28 : Lower (oddPrimorial 7) 28 5 :=
  lower_step 6 17 28 7 2
    (by decide) prime_6 lower_6_28 upper_6_2

theorem upper_8_544 : Upper (oddPrimorial 8) 544 200 :=
  upper_step 7 19 544 205 5
    (by decide) prime_7 upper_7_544 lower_7_28

theorem lower_9_12492 : Lower (oddPrimorial 9) 12492 4055 :=
  lower_step 8 23 12492 4255 200
    (by decide) prime_8 lower_8_12492 upper_8_544

theorem upper_6_431 : Upper (oddPrimorial 6) 431 170 :=
  upper_base 431 170 wheel_upper_431

theorem lower_6_25 : Lower (oddPrimorial 6) 25 6 :=
  lower_base 25 6 wheel_lower_25

theorem upper_7_431 : Upper (oddPrimorial 7) 431 164 :=
  upper_step 6 17 431 170 6
    (by decide) prime_6 upper_6_431 lower_6_25

theorem lower_6_22 : Lower (oddPrimorial 6) 22 5 :=
  lower_base 22 5 wheel_lower_22

theorem lower_7_22 : Lower (oddPrimorial 7) 22 3 :=
  lower_step 6 17 22 5 2
    (by decide) prime_6 lower_6_22 upper_6_2

theorem upper_8_431 : Upper (oddPrimorial 8) 431 161 :=
  upper_step 7 19 431 164 3
    (by decide) prime_7 upper_7_431 lower_7_22

theorem lower_8_18 : Lower (oddPrimorial 8) 18 0 :=
  lower_trivial _ _

theorem upper_9_431 : Upper (oddPrimorial 9) 431 161 :=
  upper_step 8 23 431 161 0
    (by decide) prime_8 upper_8_431 lower_8_18

theorem lower_10_12492 : Lower (oddPrimorial 10) 12492 3894 :=
  lower_step 9 29 12492 4055 161
    (by decide) prime_9 lower_9_12492 upper_9_431

theorem upper_6_403 : Upper (oddPrimorial 6) 403 159 :=
  upper_base 403 159 wheel_upper_403

theorem lower_6_23 : Lower (oddPrimorial 6) 23 5 :=
  lower_base 23 5 wheel_lower_23

theorem upper_7_403 : Upper (oddPrimorial 7) 403 154 :=
  upper_step 6 17 403 159 5
    (by decide) prime_6 upper_6_403 lower_6_23

theorem lower_6_21 : Lower (oddPrimorial 6) 21 5 :=
  lower_base 21 5 wheel_lower_21

theorem lower_7_21 : Lower (oddPrimorial 7) 21 3 :=
  lower_step 6 17 21 5 2
    (by decide) prime_6 lower_6_21 upper_6_2

theorem upper_8_403 : Upper (oddPrimorial 8) 403 151 :=
  upper_step 7 19 403 154 3
    (by decide) prime_7 upper_7_403 lower_7_21

theorem lower_6_17 : Lower (oddPrimorial 6) 17 3 :=
  lower_base 17 3 wheel_lower_17

theorem upper_6_1 : Upper (oddPrimorial 6) 1 1 :=
  upper_trivial _ _

theorem lower_7_17 : Lower (oddPrimorial 7) 17 2 :=
  lower_step 6 17 17 3 1
    (by decide) prime_6 lower_6_17 upper_6_1

theorem upper_7_1 : Upper (oddPrimorial 7) 1 1 :=
  upper_trivial _ _

theorem lower_8_17 : Lower (oddPrimorial 8) 17 1 :=
  lower_step 7 19 17 2 1
    (by decide) prime_7 lower_7_17 upper_7_1

theorem upper_9_403 : Upper (oddPrimorial 9) 403 150 :=
  upper_step 8 23 403 151 1
    (by decide) prime_8 upper_8_403 lower_8_17

theorem lower_9_13 : Lower (oddPrimorial 9) 13 0 :=
  lower_trivial _ _

theorem upper_10_403 : Upper (oddPrimorial 10) 403 150 :=
  upper_step 9 29 403 150 0
    (by decide) prime_9 upper_9_403 lower_9_13

theorem lower_11_12492 : Lower (oddPrimorial 11) 12492 3744 :=
  lower_step 10 31 12492 3894 150
    (by decide) prime_10 lower_10_12492 upper_10_403

theorem upper_6_338 : Upper (oddPrimorial 6) 338 135 :=
  upper_base 338 135 wheel_upper_338

theorem lower_6_19 : Lower (oddPrimorial 6) 19 3 :=
  lower_base 19 3 wheel_lower_19

theorem upper_7_338 : Upper (oddPrimorial 7) 338 132 :=
  upper_step 6 17 338 135 3
    (by decide) prime_6 upper_6_338 lower_6_19

theorem upper_8_338 : Upper (oddPrimorial 8) 338 130 :=
  upper_step 7 19 338 132 2
    (by decide) prime_7 upper_7_338 lower_7_17

theorem lower_8_14 : Lower (oddPrimorial 8) 14 0 :=
  lower_trivial _ _

theorem upper_9_338 : Upper (oddPrimorial 9) 338 130 :=
  upper_step 8 23 338 130 0
    (by decide) prime_8 upper_8_338 lower_8_14

theorem lower_9_11 : Lower (oddPrimorial 9) 11 0 :=
  lower_trivial _ _

theorem upper_10_338 : Upper (oddPrimorial 10) 338 130 :=
  upper_step 9 29 338 130 0
    (by decide) prime_9 upper_9_338 lower_9_11

theorem lower_10_10 : Lower (oddPrimorial 10) 10 0 :=
  lower_trivial _ _

theorem upper_11_338 : Upper (oddPrimorial 11) 338 130 :=
  upper_step 10 31 338 130 0
    (by decide) prime_10 upper_10_338 lower_10_10

theorem lower_12_12492 : Lower (oddPrimorial 12) 12492 3614 :=
  lower_step 11 37 12492 3744 130
    (by decide) prime_11 lower_11_12492 upper_11_338

theorem upper_6_305 : Upper (oddPrimorial 6) 305 123 :=
  upper_base 305 123 wheel_upper_305

theorem upper_7_305 : Upper (oddPrimorial 7) 305 120 :=
  upper_step 6 17 305 123 3
    (by decide) prime_6 upper_6_305 lower_6_17

theorem lower_6_16 : Lower (oddPrimorial 6) 16 2 :=
  lower_base 16 2 wheel_lower_16

theorem lower_7_16 : Lower (oddPrimorial 7) 16 1 :=
  lower_step 6 17 16 2 1
    (by decide) prime_6 lower_6_16 upper_6_1

theorem upper_8_305 : Upper (oddPrimorial 8) 305 119 :=
  upper_step 7 19 305 120 1
    (by decide) prime_7 upper_7_305 lower_7_16

theorem lower_8_13 : Lower (oddPrimorial 8) 13 0 :=
  lower_trivial _ _

theorem upper_9_305 : Upper (oddPrimorial 9) 305 119 :=
  upper_step 8 23 305 119 0
    (by decide) prime_8 upper_8_305 lower_8_13

theorem lower_9_10 : Lower (oddPrimorial 9) 10 0 :=
  lower_trivial _ _

theorem upper_10_305 : Upper (oddPrimorial 10) 305 119 :=
  upper_step 9 29 305 119 0
    (by decide) prime_9 upper_9_305 lower_9_10

theorem lower_10_9 : Lower (oddPrimorial 10) 9 0 :=
  lower_trivial _ _

theorem upper_11_305 : Upper (oddPrimorial 11) 305 119 :=
  upper_step 10 31 305 119 0
    (by decide) prime_10 upper_10_305 lower_10_9

theorem lower_11_8 : Lower (oddPrimorial 11) 8 0 :=
  lower_trivial _ _

theorem upper_12_305 : Upper (oddPrimorial 12) 305 119 :=
  upper_step 11 37 305 119 0
    (by decide) prime_11 upper_11_305 lower_11_8

theorem lower_13_12492 : Lower (oddPrimorial 13) 12492 3495 :=
  lower_step 12 41 12492 3614 119
    (by decide) prime_12 lower_12_12492 upper_12_305

theorem upper_6_291 : Upper (oddPrimorial 6) 291 117 :=
  upper_base 291 117 wheel_upper_291

theorem upper_7_291 : Upper (oddPrimorial 7) 291 114 :=
  upper_step 6 17 291 117 3
    (by decide) prime_6 upper_6_291 lower_6_17

theorem lower_6_15 : Lower (oddPrimorial 6) 15 2 :=
  lower_base 15 2 wheel_lower_15

theorem lower_7_15 : Lower (oddPrimorial 7) 15 1 :=
  lower_step 6 17 15 2 1
    (by decide) prime_6 lower_6_15 upper_6_1

theorem upper_8_291 : Upper (oddPrimorial 8) 291 113 :=
  upper_step 7 19 291 114 1
    (by decide) prime_7 upper_7_291 lower_7_15

theorem lower_8_12 : Lower (oddPrimorial 8) 12 0 :=
  lower_trivial _ _

theorem upper_9_291 : Upper (oddPrimorial 9) 291 113 :=
  upper_step 8 23 291 113 0
    (by decide) prime_8 upper_8_291 lower_8_12

theorem upper_10_291 : Upper (oddPrimorial 10) 291 113 :=
  upper_step 9 29 291 113 0
    (by decide) prime_9 upper_9_291 lower_9_10

theorem upper_11_291 : Upper (oddPrimorial 11) 291 113 :=
  upper_step 10 31 291 113 0
    (by decide) prime_10 upper_10_291 lower_10_9

theorem lower_11_7 : Lower (oddPrimorial 11) 7 0 :=
  lower_trivial _ _

theorem upper_12_291 : Upper (oddPrimorial 12) 291 113 :=
  upper_step 11 37 291 113 0
    (by decide) prime_11 upper_11_291 lower_11_7

theorem lower_12_7 : Lower (oddPrimorial 12) 7 0 :=
  lower_trivial _ _

theorem upper_13_291 : Upper (oddPrimorial 13) 291 113 :=
  upper_step 12 41 291 113 0
    (by decide) prime_12 upper_12_291 lower_12_7

theorem lower_14_12492 : Lower (oddPrimorial 14) 12492 3382 :=
  lower_step 13 43 12492 3495 113
    (by decide) prime_13 lower_13_12492 upper_13_291

theorem upper_6_266 : Upper (oddPrimorial 6) 266 107 :=
  upper_base 266 107 wheel_upper_266

theorem upper_7_266 : Upper (oddPrimorial 7) 266 105 :=
  upper_step 6 17 266 107 2
    (by decide) prime_6 upper_6_266 lower_6_15

theorem lower_6_14 : Lower (oddPrimorial 6) 14 2 :=
  lower_base 14 2 wheel_lower_14

theorem lower_7_14 : Lower (oddPrimorial 7) 14 1 :=
  lower_step 6 17 14 2 1
    (by decide) prime_6 lower_6_14 upper_6_1

theorem upper_8_266 : Upper (oddPrimorial 8) 266 104 :=
  upper_step 7 19 266 105 1
    (by decide) prime_7 upper_7_266 lower_7_14

theorem lower_8_11 : Lower (oddPrimorial 8) 11 0 :=
  lower_trivial _ _

theorem upper_9_266 : Upper (oddPrimorial 9) 266 104 :=
  upper_step 8 23 266 104 0
    (by decide) prime_8 upper_8_266 lower_8_11

theorem lower_9_9 : Lower (oddPrimorial 9) 9 0 :=
  lower_trivial _ _

theorem upper_10_266 : Upper (oddPrimorial 10) 266 104 :=
  upper_step 9 29 266 104 0
    (by decide) prime_9 upper_9_266 lower_9_9

theorem lower_10_8 : Lower (oddPrimorial 10) 8 0 :=
  lower_trivial _ _

theorem upper_11_266 : Upper (oddPrimorial 11) 266 104 :=
  upper_step 10 31 266 104 0
    (by decide) prime_10 upper_10_266 lower_10_8

theorem upper_12_266 : Upper (oddPrimorial 12) 266 104 :=
  upper_step 11 37 266 104 0
    (by decide) prime_11 upper_11_266 lower_11_7

theorem lower_12_6 : Lower (oddPrimorial 12) 6 0 :=
  lower_trivial _ _

theorem upper_13_266 : Upper (oddPrimorial 13) 266 104 :=
  upper_step 12 41 266 104 0
    (by decide) prime_12 upper_12_266 lower_12_6

theorem lower_13_6 : Lower (oddPrimorial 13) 6 0 :=
  lower_trivial _ _

theorem upper_14_266 : Upper (oddPrimorial 14) 266 104 :=
  upper_step 13 43 266 104 0
    (by decide) prime_13 upper_13_266 lower_13_6

theorem lower_15_12492 : Lower (oddPrimorial 15) 12492 3278 :=
  lower_step 14 47 12492 3382 104
    (by decide) prime_14 lower_14_12492 upper_14_266

theorem upper_6_236 : Upper (oddPrimorial 6) 236 96 :=
  upper_base 236 96 wheel_upper_236

theorem lower_6_13 : Lower (oddPrimorial 6) 13 2 :=
  lower_base 13 2 wheel_lower_13

theorem upper_7_236 : Upper (oddPrimorial 7) 236 94 :=
  upper_step 6 17 236 96 2
    (by decide) prime_6 upper_6_236 lower_6_13

theorem lower_7_12 : Lower (oddPrimorial 7) 12 0 :=
  lower_trivial _ _

theorem upper_8_236 : Upper (oddPrimorial 8) 236 94 :=
  upper_step 7 19 236 94 0
    (by decide) prime_7 upper_7_236 lower_7_12

theorem lower_8_10 : Lower (oddPrimorial 8) 10 0 :=
  lower_trivial _ _

theorem upper_9_236 : Upper (oddPrimorial 9) 236 94 :=
  upper_step 8 23 236 94 0
    (by decide) prime_8 upper_8_236 lower_8_10

theorem lower_9_8 : Lower (oddPrimorial 9) 8 0 :=
  lower_trivial _ _

theorem upper_10_236 : Upper (oddPrimorial 10) 236 94 :=
  upper_step 9 29 236 94 0
    (by decide) prime_9 upper_9_236 lower_9_8

theorem lower_10_7 : Lower (oddPrimorial 10) 7 0 :=
  lower_trivial _ _

theorem upper_11_236 : Upper (oddPrimorial 11) 236 94 :=
  upper_step 10 31 236 94 0
    (by decide) prime_10 upper_10_236 lower_10_7

theorem lower_11_6 : Lower (oddPrimorial 11) 6 0 :=
  lower_trivial _ _

theorem upper_12_236 : Upper (oddPrimorial 12) 236 94 :=
  upper_step 11 37 236 94 0
    (by decide) prime_11 upper_11_236 lower_11_6

theorem lower_12_5 : Lower (oddPrimorial 12) 5 0 :=
  lower_trivial _ _

theorem upper_13_236 : Upper (oddPrimorial 13) 236 94 :=
  upper_step 12 41 236 94 0
    (by decide) prime_12 upper_12_236 lower_12_5

theorem lower_13_5 : Lower (oddPrimorial 13) 5 0 :=
  lower_trivial _ _

theorem upper_14_236 : Upper (oddPrimorial 14) 236 94 :=
  upper_step 13 43 236 94 0
    (by decide) prime_13 upper_13_236 lower_13_5

theorem lower_14_5 : Lower (oddPrimorial 14) 5 0 :=
  lower_trivial _ _

theorem upper_15_236 : Upper (oddPrimorial 15) 236 94 :=
  upper_step 14 47 236 94 0
    (by decide) prime_14 upper_14_236 lower_14_5

theorem lower_16_12492 : Lower (oddPrimorial 16) 12492 3184 :=
  lower_step 15 53 12492 3278 94
    (by decide) prime_15 lower_15_12492 upper_15_236

theorem upper_6_212 : Upper (oddPrimorial 6) 212 85 :=
  upper_base 212 85 wheel_upper_212

theorem lower_6_12 : Lower (oddPrimorial 6) 12 1 :=
  lower_base 12 1 wheel_lower_12

theorem upper_7_212 : Upper (oddPrimorial 7) 212 84 :=
  upper_step 6 17 212 85 1
    (by decide) prime_6 upper_6_212 lower_6_12

theorem lower_7_11 : Lower (oddPrimorial 7) 11 0 :=
  lower_trivial _ _

theorem upper_8_212 : Upper (oddPrimorial 8) 212 84 :=
  upper_step 7 19 212 84 0
    (by decide) prime_7 upper_7_212 lower_7_11

theorem lower_8_9 : Lower (oddPrimorial 8) 9 0 :=
  lower_trivial _ _

theorem upper_9_212 : Upper (oddPrimorial 9) 212 84 :=
  upper_step 8 23 212 84 0
    (by decide) prime_8 upper_8_212 lower_8_9

theorem lower_9_7 : Lower (oddPrimorial 9) 7 0 :=
  lower_trivial _ _

theorem upper_10_212 : Upper (oddPrimorial 10) 212 84 :=
  upper_step 9 29 212 84 0
    (by decide) prime_9 upper_9_212 lower_9_7

theorem lower_10_6 : Lower (oddPrimorial 10) 6 0 :=
  lower_trivial _ _

theorem upper_11_212 : Upper (oddPrimorial 11) 212 84 :=
  upper_step 10 31 212 84 0
    (by decide) prime_10 upper_10_212 lower_10_6

theorem lower_11_5 : Lower (oddPrimorial 11) 5 0 :=
  lower_trivial _ _

theorem upper_12_212 : Upper (oddPrimorial 12) 212 84 :=
  upper_step 11 37 212 84 0
    (by decide) prime_11 upper_11_212 lower_11_5

theorem upper_13_212 : Upper (oddPrimorial 13) 212 84 :=
  upper_step 12 41 212 84 0
    (by decide) prime_12 upper_12_212 lower_12_5

theorem lower_13_4 : Lower (oddPrimorial 13) 4 0 :=
  lower_trivial _ _

theorem upper_14_212 : Upper (oddPrimorial 14) 212 84 :=
  upper_step 13 43 212 84 0
    (by decide) prime_13 upper_13_212 lower_13_4

theorem lower_14_4 : Lower (oddPrimorial 14) 4 0 :=
  lower_trivial _ _

theorem upper_15_212 : Upper (oddPrimorial 15) 212 84 :=
  upper_step 14 47 212 84 0
    (by decide) prime_14 upper_14_212 lower_14_4

theorem lower_15_4 : Lower (oddPrimorial 15) 4 0 :=
  lower_trivial _ _

theorem upper_16_212 : Upper (oddPrimorial 16) 212 84 :=
  upper_step 15 53 212 84 0
    (by decide) prime_15 upper_15_212 lower_15_4

theorem lower_17_12492 : Lower (oddPrimorial 17) 12492 3100 :=
  lower_step 16 59 12492 3184 84
    (by decide) prime_16 lower_16_12492 upper_16_212

theorem upper_6_205 : Upper (oddPrimorial 6) 205 83 :=
  upper_base 205 83 wheel_upper_205

theorem upper_7_205 : Upper (oddPrimorial 7) 205 82 :=
  upper_step 6 17 205 83 1
    (by decide) prime_6 upper_6_205 lower_6_12

theorem lower_7_10 : Lower (oddPrimorial 7) 10 0 :=
  lower_trivial _ _

theorem upper_8_205 : Upper (oddPrimorial 8) 205 82 :=
  upper_step 7 19 205 82 0
    (by decide) prime_7 upper_7_205 lower_7_10

theorem lower_8_8 : Lower (oddPrimorial 8) 8 0 :=
  lower_trivial _ _

theorem upper_9_205 : Upper (oddPrimorial 9) 205 82 :=
  upper_step 8 23 205 82 0
    (by decide) prime_8 upper_8_205 lower_8_8

theorem upper_10_205 : Upper (oddPrimorial 10) 205 82 :=
  upper_step 9 29 205 82 0
    (by decide) prime_9 upper_9_205 lower_9_7

theorem upper_11_205 : Upper (oddPrimorial 11) 205 82 :=
  upper_step 10 31 205 82 0
    (by decide) prime_10 upper_10_205 lower_10_6

theorem upper_12_205 : Upper (oddPrimorial 12) 205 82 :=
  upper_step 11 37 205 82 0
    (by decide) prime_11 upper_11_205 lower_11_5

theorem upper_13_205 : Upper (oddPrimorial 13) 205 82 :=
  upper_step 12 41 205 82 0
    (by decide) prime_12 upper_12_205 lower_12_5

theorem upper_14_205 : Upper (oddPrimorial 14) 205 82 :=
  upper_step 13 43 205 82 0
    (by decide) prime_13 upper_13_205 lower_13_4

theorem upper_15_205 : Upper (oddPrimorial 15) 205 82 :=
  upper_step 14 47 205 82 0
    (by decide) prime_14 upper_14_205 lower_14_4

theorem lower_15_3 : Lower (oddPrimorial 15) 3 0 :=
  lower_trivial _ _

theorem upper_16_205 : Upper (oddPrimorial 16) 205 82 :=
  upper_step 15 53 205 82 0
    (by decide) prime_15 upper_15_205 lower_15_3

theorem lower_16_3 : Lower (oddPrimorial 16) 3 0 :=
  lower_trivial _ _

theorem upper_17_205 : Upper (oddPrimorial 17) 205 82 :=
  upper_step 16 59 205 82 0
    (by decide) prime_16 upper_16_205 lower_16_3

theorem lower_18_12492 : Lower (oddPrimorial 18) 12492 3018 :=
  lower_step 17 61 12492 3100 82
    (by decide) prime_17 lower_17_12492 upper_17_205

theorem upper_6_187 : Upper (oddPrimorial 6) 187 76 :=
  upper_base 187 76 wheel_upper_187

theorem lower_6_11 : Lower (oddPrimorial 6) 11 1 :=
  lower_base 11 1 wheel_lower_11

theorem upper_7_187 : Upper (oddPrimorial 7) 187 75 :=
  upper_step 6 17 187 76 1
    (by decide) prime_6 upper_6_187 lower_6_11

theorem lower_7_9 : Lower (oddPrimorial 7) 9 0 :=
  lower_trivial _ _

theorem upper_8_187 : Upper (oddPrimorial 8) 187 75 :=
  upper_step 7 19 187 75 0
    (by decide) prime_7 upper_7_187 lower_7_9

theorem upper_9_187 : Upper (oddPrimorial 9) 187 75 :=
  upper_step 8 23 187 75 0
    (by decide) prime_8 upper_8_187 lower_8_8

theorem lower_9_6 : Lower (oddPrimorial 9) 6 0 :=
  lower_trivial _ _

theorem upper_10_187 : Upper (oddPrimorial 10) 187 75 :=
  upper_step 9 29 187 75 0
    (by decide) prime_9 upper_9_187 lower_9_6

theorem upper_11_187 : Upper (oddPrimorial 11) 187 75 :=
  upper_step 10 31 187 75 0
    (by decide) prime_10 upper_10_187 lower_10_6

theorem upper_12_187 : Upper (oddPrimorial 12) 187 75 :=
  upper_step 11 37 187 75 0
    (by decide) prime_11 upper_11_187 lower_11_5

theorem lower_12_4 : Lower (oddPrimorial 12) 4 0 :=
  lower_trivial _ _

theorem upper_13_187 : Upper (oddPrimorial 13) 187 75 :=
  upper_step 12 41 187 75 0
    (by decide) prime_12 upper_12_187 lower_12_4

theorem upper_14_187 : Upper (oddPrimorial 14) 187 75 :=
  upper_step 13 43 187 75 0
    (by decide) prime_13 upper_13_187 lower_13_4

theorem lower_14_3 : Lower (oddPrimorial 14) 3 0 :=
  lower_trivial _ _

theorem upper_15_187 : Upper (oddPrimorial 15) 187 75 :=
  upper_step 14 47 187 75 0
    (by decide) prime_14 upper_14_187 lower_14_3

theorem upper_16_187 : Upper (oddPrimorial 16) 187 75 :=
  upper_step 15 53 187 75 0
    (by decide) prime_15 upper_15_187 lower_15_3

theorem upper_17_187 : Upper (oddPrimorial 17) 187 75 :=
  upper_step 16 59 187 75 0
    (by decide) prime_16 upper_16_187 lower_16_3

theorem lower_17_3 : Lower (oddPrimorial 17) 3 0 :=
  lower_trivial _ _

theorem upper_18_187 : Upper (oddPrimorial 18) 187 75 :=
  upper_step 17 61 187 75 0
    (by decide) prime_17 upper_17_187 lower_17_3

theorem lower_19_12492 : Lower (oddPrimorial 19) 12492 2943 :=
  lower_step 18 67 12492 3018 75
    (by decide) prime_18 lower_18_12492 upper_18_187

theorem upper_6_176 : Upper (oddPrimorial 6) 176 72 :=
  upper_base 176 72 wheel_upper_176

theorem lower_6_10 : Lower (oddPrimorial 6) 10 0 :=
  lower_trivial _ _

theorem upper_7_176 : Upper (oddPrimorial 7) 176 72 :=
  upper_step 6 17 176 72 0
    (by decide) prime_6 upper_6_176 lower_6_10

theorem upper_8_176 : Upper (oddPrimorial 8) 176 72 :=
  upper_step 7 19 176 72 0
    (by decide) prime_7 upper_7_176 lower_7_9

theorem lower_8_7 : Lower (oddPrimorial 8) 7 0 :=
  lower_trivial _ _

theorem upper_9_176 : Upper (oddPrimorial 9) 176 72 :=
  upper_step 8 23 176 72 0
    (by decide) prime_8 upper_8_176 lower_8_7

theorem upper_10_176 : Upper (oddPrimorial 10) 176 72 :=
  upper_step 9 29 176 72 0
    (by decide) prime_9 upper_9_176 lower_9_6

theorem lower_10_5 : Lower (oddPrimorial 10) 5 0 :=
  lower_trivial _ _

theorem upper_11_176 : Upper (oddPrimorial 11) 176 72 :=
  upper_step 10 31 176 72 0
    (by decide) prime_10 upper_10_176 lower_10_5

theorem lower_11_4 : Lower (oddPrimorial 11) 4 0 :=
  lower_trivial _ _

theorem upper_12_176 : Upper (oddPrimorial 12) 176 72 :=
  upper_step 11 37 176 72 0
    (by decide) prime_11 upper_11_176 lower_11_4

theorem upper_13_176 : Upper (oddPrimorial 13) 176 72 :=
  upper_step 12 41 176 72 0
    (by decide) prime_12 upper_12_176 lower_12_4

theorem upper_14_176 : Upper (oddPrimorial 14) 176 72 :=
  upper_step 13 43 176 72 0
    (by decide) prime_13 upper_13_176 lower_13_4

theorem upper_15_176 : Upper (oddPrimorial 15) 176 72 :=
  upper_step 14 47 176 72 0
    (by decide) prime_14 upper_14_176 lower_14_3

theorem upper_16_176 : Upper (oddPrimorial 16) 176 72 :=
  upper_step 15 53 176 72 0
    (by decide) prime_15 upper_15_176 lower_15_3

theorem lower_16_2 : Lower (oddPrimorial 16) 2 0 :=
  lower_trivial _ _

theorem upper_17_176 : Upper (oddPrimorial 17) 176 72 :=
  upper_step 16 59 176 72 0
    (by decide) prime_16 upper_16_176 lower_16_2

theorem lower_17_2 : Lower (oddPrimorial 17) 2 0 :=
  lower_trivial _ _

theorem upper_18_176 : Upper (oddPrimorial 18) 176 72 :=
  upper_step 17 61 176 72 0
    (by decide) prime_17 upper_17_176 lower_17_2

theorem lower_18_2 : Lower (oddPrimorial 18) 2 0 :=
  lower_trivial _ _

theorem upper_19_176 : Upper (oddPrimorial 19) 176 72 :=
  upper_step 18 67 176 72 0
    (by decide) prime_18 upper_18_176 lower_18_2

theorem lower_20_12492 : Lower (oddPrimorial 20) 12492 2871 :=
  lower_step 19 71 12492 2943 72
    (by decide) prime_19 lower_19_12492 upper_19_176

theorem upper_6_172 : Upper (oddPrimorial 6) 172 71 :=
  upper_base 172 71 wheel_upper_172

theorem upper_7_172 : Upper (oddPrimorial 7) 172 71 :=
  upper_step 6 17 172 71 0
    (by decide) prime_6 upper_6_172 lower_6_10

theorem upper_8_172 : Upper (oddPrimorial 8) 172 71 :=
  upper_step 7 19 172 71 0
    (by decide) prime_7 upper_7_172 lower_7_9

theorem upper_9_172 : Upper (oddPrimorial 9) 172 71 :=
  upper_step 8 23 172 71 0
    (by decide) prime_8 upper_8_172 lower_8_7

theorem lower_9_5 : Lower (oddPrimorial 9) 5 0 :=
  lower_trivial _ _

theorem upper_10_172 : Upper (oddPrimorial 10) 172 71 :=
  upper_step 9 29 172 71 0
    (by decide) prime_9 upper_9_172 lower_9_5

theorem upper_11_172 : Upper (oddPrimorial 11) 172 71 :=
  upper_step 10 31 172 71 0
    (by decide) prime_10 upper_10_172 lower_10_5

theorem upper_12_172 : Upper (oddPrimorial 12) 172 71 :=
  upper_step 11 37 172 71 0
    (by decide) prime_11 upper_11_172 lower_11_4

theorem upper_13_172 : Upper (oddPrimorial 13) 172 71 :=
  upper_step 12 41 172 71 0
    (by decide) prime_12 upper_12_172 lower_12_4

theorem upper_14_172 : Upper (oddPrimorial 14) 172 71 :=
  upper_step 13 43 172 71 0
    (by decide) prime_13 upper_13_172 lower_13_4

theorem upper_15_172 : Upper (oddPrimorial 15) 172 71 :=
  upper_step 14 47 172 71 0
    (by decide) prime_14 upper_14_172 lower_14_3

theorem upper_16_172 : Upper (oddPrimorial 16) 172 71 :=
  upper_step 15 53 172 71 0
    (by decide) prime_15 upper_15_172 lower_15_3

theorem upper_17_172 : Upper (oddPrimorial 17) 172 71 :=
  upper_step 16 59 172 71 0
    (by decide) prime_16 upper_16_172 lower_16_2

theorem upper_18_172 : Upper (oddPrimorial 18) 172 71 :=
  upper_step 17 61 172 71 0
    (by decide) prime_17 upper_17_172 lower_17_2

theorem upper_19_172 : Upper (oddPrimorial 19) 172 71 :=
  upper_step 18 67 172 71 0
    (by decide) prime_18 upper_18_172 lower_18_2

theorem lower_19_2 : Lower (oddPrimorial 19) 2 0 :=
  lower_trivial _ _

theorem upper_20_172 : Upper (oddPrimorial 20) 172 71 :=
  upper_step 19 71 172 71 0
    (by decide) prime_19 upper_19_172 lower_19_2

theorem lower_21_12492 : Lower (oddPrimorial 21) 12492 2800 :=
  lower_step 20 73 12492 2871 71
    (by decide) prime_20 lower_20_12492 upper_20_172

theorem upper_6_159 : Upper (oddPrimorial 6) 159 66 :=
  upper_base 159 66 wheel_upper_159

theorem lower_6_9 : Lower (oddPrimorial 6) 9 0 :=
  lower_trivial _ _

theorem upper_7_159 : Upper (oddPrimorial 7) 159 66 :=
  upper_step 6 17 159 66 0
    (by decide) prime_6 upper_6_159 lower_6_9

theorem lower_7_8 : Lower (oddPrimorial 7) 8 0 :=
  lower_trivial _ _

theorem upper_8_159 : Upper (oddPrimorial 8) 159 66 :=
  upper_step 7 19 159 66 0
    (by decide) prime_7 upper_7_159 lower_7_8

theorem lower_8_6 : Lower (oddPrimorial 8) 6 0 :=
  lower_trivial _ _

theorem upper_9_159 : Upper (oddPrimorial 9) 159 66 :=
  upper_step 8 23 159 66 0
    (by decide) prime_8 upper_8_159 lower_8_6

theorem upper_10_159 : Upper (oddPrimorial 10) 159 66 :=
  upper_step 9 29 159 66 0
    (by decide) prime_9 upper_9_159 lower_9_5

theorem upper_11_159 : Upper (oddPrimorial 11) 159 66 :=
  upper_step 10 31 159 66 0
    (by decide) prime_10 upper_10_159 lower_10_5

theorem upper_12_159 : Upper (oddPrimorial 12) 159 66 :=
  upper_step 11 37 159 66 0
    (by decide) prime_11 upper_11_159 lower_11_4

theorem lower_12_3 : Lower (oddPrimorial 12) 3 0 :=
  lower_trivial _ _

theorem upper_13_159 : Upper (oddPrimorial 13) 159 66 :=
  upper_step 12 41 159 66 0
    (by decide) prime_12 upper_12_159 lower_12_3

theorem lower_13_3 : Lower (oddPrimorial 13) 3 0 :=
  lower_trivial _ _

theorem upper_14_159 : Upper (oddPrimorial 14) 159 66 :=
  upper_step 13 43 159 66 0
    (by decide) prime_13 upper_13_159 lower_13_3

theorem upper_15_159 : Upper (oddPrimorial 15) 159 66 :=
  upper_step 14 47 159 66 0
    (by decide) prime_14 upper_14_159 lower_14_3

theorem upper_16_159 : Upper (oddPrimorial 16) 159 66 :=
  upper_step 15 53 159 66 0
    (by decide) prime_15 upper_15_159 lower_15_3

theorem upper_17_159 : Upper (oddPrimorial 17) 159 66 :=
  upper_step 16 59 159 66 0
    (by decide) prime_16 upper_16_159 lower_16_2

theorem upper_18_159 : Upper (oddPrimorial 18) 159 66 :=
  upper_step 17 61 159 66 0
    (by decide) prime_17 upper_17_159 lower_17_2

theorem upper_19_159 : Upper (oddPrimorial 19) 159 66 :=
  upper_step 18 67 159 66 0
    (by decide) prime_18 upper_18_159 lower_18_2

theorem upper_20_159 : Upper (oddPrimorial 20) 159 66 :=
  upper_step 19 71 159 66 0
    (by decide) prime_19 upper_19_159 lower_19_2

theorem lower_20_2 : Lower (oddPrimorial 20) 2 0 :=
  lower_trivial _ _

theorem upper_21_159 : Upper (oddPrimorial 21) 159 66 :=
  upper_step 20 73 159 66 0
    (by decide) prime_20 upper_20_159 lower_20_2

theorem lower_22_12492 : Lower (oddPrimorial 22) 12492 2734 :=
  lower_step 21 79 12492 2800 66
    (by decide) prime_21 lower_21_12492 upper_21_159

theorem upper_6_151 : Upper (oddPrimorial 6) 151 63 :=
  upper_base 151 63 wheel_upper_151

theorem lower_6_8 : Lower (oddPrimorial 6) 8 0 :=
  lower_trivial _ _

theorem upper_7_151 : Upper (oddPrimorial 7) 151 63 :=
  upper_step 6 17 151 63 0
    (by decide) prime_6 upper_6_151 lower_6_8

theorem lower_7_7 : Lower (oddPrimorial 7) 7 0 :=
  lower_trivial _ _

theorem upper_8_151 : Upper (oddPrimorial 8) 151 63 :=
  upper_step 7 19 151 63 0
    (by decide) prime_7 upper_7_151 lower_7_7

theorem upper_9_151 : Upper (oddPrimorial 9) 151 63 :=
  upper_step 8 23 151 63 0
    (by decide) prime_8 upper_8_151 lower_8_6

theorem upper_10_151 : Upper (oddPrimorial 10) 151 63 :=
  upper_step 9 29 151 63 0
    (by decide) prime_9 upper_9_151 lower_9_5

theorem lower_10_4 : Lower (oddPrimorial 10) 4 0 :=
  lower_trivial _ _

theorem upper_11_151 : Upper (oddPrimorial 11) 151 63 :=
  upper_step 10 31 151 63 0
    (by decide) prime_10 upper_10_151 lower_10_4

theorem upper_12_151 : Upper (oddPrimorial 12) 151 63 :=
  upper_step 11 37 151 63 0
    (by decide) prime_11 upper_11_151 lower_11_4

theorem upper_13_151 : Upper (oddPrimorial 13) 151 63 :=
  upper_step 12 41 151 63 0
    (by decide) prime_12 upper_12_151 lower_12_3

theorem upper_14_151 : Upper (oddPrimorial 14) 151 63 :=
  upper_step 13 43 151 63 0
    (by decide) prime_13 upper_13_151 lower_13_3

theorem upper_15_151 : Upper (oddPrimorial 15) 151 63 :=
  upper_step 14 47 151 63 0
    (by decide) prime_14 upper_14_151 lower_14_3

theorem lower_15_2 : Lower (oddPrimorial 15) 2 0 :=
  lower_trivial _ _

end JacobsthalH188
