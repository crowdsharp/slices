import H612.Sieve4_0
import H612.Sieve4_1


namespace JacobsthalH612
open JacobsthalFormal

theorem lower_4_223582 : Lower (oddPrimorial 4) 223582 102207 :=
  lower_base 223582 15 wheel_lower_37

theorem lower_5_223582 : Lower (oddPrimorial 5) 223582 92913 :=
  lower_step 4 11 223582 102207 9294
    (by decide) prime_4 lower_4_223582 upper_4_20326

theorem lower_6_223582 : Lower (oddPrimorial 6) 223582 85762 :=
  lower_step 5 13 223582 92913 7151
    (by decide) prime_5 lower_5_223582 upper_5_17199

theorem lower_7_223582 : Lower (oddPrimorial 7) 223582 80710 :=
  lower_step 6 17 223582 85762 5052
    (by decide) prime_6 lower_6_223582 upper_6_13152

theorem lower_8_223582 : Lower (oddPrimorial 8) 223582 76448 :=
  lower_step 7 19 223582 80710 4262
    (by decide) prime_7 lower_7_223582 upper_7_11768

theorem lower_9_223582 : Lower (oddPrimorial 9) 223582 73095 :=
  lower_step 8 23 223582 76448 3353
    (by decide) prime_8 lower_8_223582 upper_8_9721

theorem lower_10_223582 : Lower (oddPrimorial 10) 223582 70535 :=
  lower_step 9 29 223582 73095 2560
    (by decide) prime_9 lower_9_223582 upper_9_7710

theorem lower_11_223582 : Lower (oddPrimorial 11) 223582 68203 :=
  lower_step 10 31 223582 70535 2332
    (by decide) prime_10 lower_10_223582 upper_10_7213

theorem lower_12_223582 : Lower (oddPrimorial 12) 223582 66288 :=
  lower_step 11 37 223582 68203 1915
    (by decide) prime_11 lower_11_223582 upper_11_6043

theorem lower_13_223582 : Lower (oddPrimorial 13) 223582 64582 :=
  lower_step 12 41 223582 66288 1706
    (by decide) prime_12 lower_12_223582 upper_12_5454

theorem lower_14_223582 : Lower (oddPrimorial 14) 223582 62972 :=
  lower_step 13 43 223582 64582 1610
    (by decide) prime_13 lower_13_223582 upper_13_5200

theorem lower_15_223582 : Lower (oddPrimorial 15) 223582 61506 :=
  lower_step 14 47 223582 62972 1466
    (by decide) prime_14 lower_14_223582 upper_14_4758

theorem lower_16_223582 : Lower (oddPrimorial 16) 223582 60201 :=
  lower_step 15 53 223582 61506 1305
    (by decide) prime_15 lower_15_223582 upper_15_4219

theorem lower_17_223582 : Lower (oddPrimorial 17) 223582 59023 :=
  lower_step 16 59 223582 60201 1178
    (by decide) prime_16 lower_16_223582 upper_16_3790

theorem lower_18_223582 : Lower (oddPrimorial 18) 223582 57877 :=
  lower_step 17 61 223582 59023 1146
    (by decide) prime_17 lower_17_223582 upper_17_3666

theorem lower_19_223582 : Lower (oddPrimorial 19) 223582 56825 :=
  lower_step 18 67 223582 57877 1052
    (by decide) prime_18 lower_18_223582 upper_18_3338

theorem lower_20_223582 : Lower (oddPrimorial 20) 223582 55833 :=
  lower_step 19 71 223582 56825 992
    (by decide) prime_19 lower_19_223582 upper_19_3150

theorem lower_21_223582 : Lower (oddPrimorial 21) 223582 54863 :=
  lower_step 20 73 223582 55833 970
    (by decide) prime_20 lower_20_223582 upper_20_3063

theorem lower_22_223582 : Lower (oddPrimorial 22) 223582 53960 :=
  lower_step 21 79 223582 54863 903
    (by decide) prime_21 lower_21_223582 upper_21_2831

theorem lower_23_223582 : Lower (oddPrimorial 23) 223582 53097 :=
  lower_step 22 83 223582 53960 863
    (by decide) prime_22 lower_22_223582 upper_22_2694

theorem lower_24_223582 : Lower (oddPrimorial 24) 223582 52286 :=
  lower_step 23 89 223582 53097 811
    (by decide) prime_23 lower_23_223582 upper_23_2513

theorem lower_25_223582 : Lower (oddPrimorial 25) 223582 51536 :=
  lower_step 24 97 223582 52286 750
    (by decide) prime_24 lower_24_223582 upper_24_2305

theorem lower_26_223582 : Lower (oddPrimorial 26) 223582 50812 :=
  lower_step 25 101 223582 51536 724
    (by decide) prime_25 lower_25_223582 upper_25_2214

theorem lower_27_223582 : Lower (oddPrimorial 27) 223582 50100 :=
  lower_step 26 103 223582 50812 712
    (by decide) prime_26 lower_26_223582 upper_26_2171

theorem lower_28_223582 : Lower (oddPrimorial 28) 223582 49413 :=
  lower_step 27 107 223582 50100 687
    (by decide) prime_27 lower_27_223582 upper_27_2090

theorem lower_29_223582 : Lower (oddPrimorial 29) 223582 48740 :=
  lower_step 28 109 223582 49413 673
    (by decide) prime_28 lower_28_223582 upper_28_2052

theorem lower_30_223582 : Lower (oddPrimorial 30) 223582 48089 :=
  lower_step 29 113 223582 48740 651
    (by decide) prime_29 lower_29_223582 upper_29_1979

theorem lower_31_223582 : Lower (oddPrimorial 31) 223582 47504 :=
  lower_step 30 127 223582 48089 585
    (by decide) prime_30 lower_30_223582 upper_30_1761

theorem lower_32_223582 : Lower (oddPrimorial 32) 223582 46932 :=
  lower_step 31 131 223582 47504 572
    (by decide) prime_31 lower_31_223582 upper_31_1707

theorem lower_33_223582 : Lower (oddPrimorial 33) 223582 46385 :=
  lower_step 32 137 223582 46932 547
    (by decide) prime_32 lower_32_223582 upper_32_1632

theorem lower_34_223582 : Lower (oddPrimorial 34) 223582 45845 :=
  lower_step 33 139 223582 46385 540
    (by decide) prime_33 lower_33_223582 upper_33_1609

theorem lower_35_223582 : Lower (oddPrimorial 35) 223582 45338 :=
  lower_step 34 149 223582 45845 507
    (by decide) prime_34 lower_34_223582 upper_34_1501

theorem lower_36_223582 : Lower (oddPrimorial 36) 223582 44840 :=
  lower_step 35 151 223582 45338 498
    (by decide) prime_35 lower_35_223582 upper_35_1481

theorem lower_37_223582 : Lower (oddPrimorial 37) 223582 44357 :=
  lower_step 36 157 223582 44840 483
    (by decide) prime_36 lower_36_223582 upper_36_1425

theorem lower_38_223582 : Lower (oddPrimorial 38) 223582 43890 :=
  lower_step 37 163 223582 44357 467
    (by decide) prime_37 lower_37_223582 upper_37_1372

theorem lower_39_223582 : Lower (oddPrimorial 39) 223582 43433 :=
  lower_step 38 167 223582 43890 457
    (by decide) prime_38 lower_38_223582 upper_38_1339

theorem lower_40_223582 : Lower (oddPrimorial 40) 223582 42991 :=
  lower_step 39 173 223582 43433 442
    (by decide) prime_39 lower_39_223582 upper_39_1293

theorem lower_41_223582 : Lower (oddPrimorial 41) 223582 42561 :=
  lower_step 40 179 223582 42991 430
    (by decide) prime_40 lower_40_223582 upper_40_1250

theorem lower_42_223582 : Lower (oddPrimorial 42) 223582 42137 :=
  lower_step 41 181 223582 42561 424
    (by decide) prime_41 lower_41_223582 upper_41_1236

theorem lower_43_223582 : Lower (oddPrimorial 43) 223582 41734 :=
  lower_step 42 191 223582 42137 403
    (by decide) prime_42 lower_42_223582 upper_42_1171

theorem lower_44_223582 : Lower (oddPrimorial 44) 223582 41336 :=
  lower_step 43 193 223582 41734 398
    (by decide) prime_43 lower_43_223582 upper_43_1159

theorem lower_45_223582 : Lower (oddPrimorial 45) 223582 40947 :=
  lower_step 44 197 223582 41336 389
    (by decide) prime_44 lower_44_223582 upper_44_1135

theorem lower_46_223582 : Lower (oddPrimorial 46) 223582 40561 :=
  lower_step 45 199 223582 40947 386
    (by decide) prime_45 lower_45_223582 upper_45_1124

theorem lower_47_223582 : Lower (oddPrimorial 47) 223582 40192 :=
  lower_step 46 211 223582 40561 369
    (by decide) prime_46 lower_46_223582 upper_46_1060

theorem lower_48_223582 : Lower (oddPrimorial 48) 223582 39842 :=
  lower_step 47 223 223582 40192 350
    (by decide) prime_47 lower_47_223582 upper_47_1003

theorem lower_49_223582 : Lower (oddPrimorial 49) 223582 39498 :=
  lower_step 48 227 223582 39842 344
    (by decide) prime_48 lower_48_223582 upper_48_985

theorem lower_50_223582 : Lower (oddPrimorial 50) 223582 39156 :=
  lower_step 49 229 223582 39498 342
    (by decide) prime_49 lower_49_223582 upper_49_977

theorem lower_51_223582 : Lower (oddPrimorial 51) 223582 38819 :=
  lower_step 50 233 223582 39156 337
    (by decide) prime_50 lower_50_223582 upper_50_960

theorem lower_52_223582 : Lower (oddPrimorial 52) 223582 38489 :=
  lower_step 51 239 223582 38819 330
    (by decide) prime_51 lower_51_223582 upper_51_936

theorem lower_53_223582 : Lower (oddPrimorial 53) 223582 38164 :=
  lower_step 52 241 223582 38489 325
    (by decide) prime_52 lower_52_223582 upper_52_928

theorem lower_54_223582 : Lower (oddPrimorial 54) 223582 37849 :=
  lower_step 53 251 223582 38164 315
    (by decide) prime_53 lower_53_223582 upper_53_891

theorem lower_55_223582 : Lower (oddPrimorial 55) 223582 37542 :=
  lower_step 54 257 223582 37849 307
    (by decide) prime_54 lower_54_223582 upper_54_870

theorem lower_56_223582 : Lower (oddPrimorial 56) 223582 37241 :=
  lower_step 55 263 223582 37542 301
    (by decide) prime_55 lower_55_223582 upper_55_851

theorem lower_57_223582 : Lower (oddPrimorial 57) 223582 36947 :=
  lower_step 56 269 223582 37241 294
    (by decide) prime_56 lower_56_223582 upper_56_832

theorem lower_58_223582 : Lower (oddPrimorial 58) 223582 36656 :=
  lower_step 57 271 223582 36947 291
    (by decide) prime_57 lower_57_223582 upper_57_826

theorem lower_59_223582 : Lower (oddPrimorial 59) 223582 36369 :=
  lower_step 58 277 223582 36656 287
    (by decide) prime_58 lower_58_223582 upper_58_808

theorem lower_60_223582 : Lower (oddPrimorial 60) 223582 36083 :=
  lower_step 59 281 223582 36369 286
    (by decide) prime_59 lower_59_223582 upper_59_796

theorem lower_61_223582 : Lower (oddPrimorial 61) 223582 35800 :=
  lower_step 60 283 223582 36083 283
    (by decide) prime_60 lower_60_223582 upper_60_791

theorem lower_62_223582 : Lower (oddPrimorial 62) 223582 35527 :=
  lower_step 61 293 223582 35800 273
    (by decide) prime_61 lower_61_223582 upper_61_764

theorem lower_63_223582 : Lower (oddPrimorial 63) 223582 35266 :=
  lower_step 62 307 223582 35527 261
    (by decide) prime_62 lower_62_223582 upper_62_729

theorem lower_64_223582 : Lower (oddPrimorial 64) 223582 35007 :=
  lower_step 63 311 223582 35266 259
    (by decide) prime_63 lower_63_223582 upper_63_719

theorem lower_65_223582 : Lower (oddPrimorial 65) 223582 34750 :=
  lower_step 64 313 223582 35007 257
    (by decide) prime_64 lower_64_223582 upper_64_715

theorem lower_66_223582 : Lower (oddPrimorial 66) 223582 34496 :=
  lower_step 65 317 223582 34750 254
    (by decide) prime_65 lower_65_223582 upper_65_706

theorem lower_67_223582 : Lower (oddPrimorial 67) 223582 34252 :=
  lower_step 66 331 223582 34496 244
    (by decide) prime_66 lower_66_223582 upper_66_676

theorem lower_68_223582 : Lower (oddPrimorial 68) 223582 34012 :=
  lower_step 67 337 223582 34252 240
    (by decide) prime_67 lower_67_223582 upper_67_664

theorem lower_69_223582 : Lower (oddPrimorial 69) 223582 33779 :=
  lower_step 68 347 223582 34012 233
    (by decide) prime_68 lower_68_223582 upper_68_645

theorem lower_70_223582 : Lower (oddPrimorial 70) 223582 33547 :=
  lower_step 69 349 223582 33779 232
    (by decide) prime_69 lower_69_223582 upper_69_641

theorem lower_71_223582 : Lower (oddPrimorial 71) 223582 33318 :=
  lower_step 70 353 223582 33547 229
    (by decide) prime_70 lower_70_223582 upper_70_634

theorem lower_72_223582 : Lower (oddPrimorial 72) 223582 33092 :=
  lower_step 71 359 223582 33318 226
    (by decide) prime_71 lower_71_223582 upper_71_623

theorem lower_73_223582 : Lower (oddPrimorial 73) 223582 32869 :=
  lower_step 72 367 223582 33092 223
    (by decide) prime_72 lower_72_223582 upper_72_610

theorem lower_74_223582 : Lower (oddPrimorial 74) 223582 32649 :=
  lower_step 73 373 223582 32869 220
    (by decide) prime_73 lower_73_223582 upper_73_600

theorem lower_75_223582 : Lower (oddPrimorial 75) 223582 32432 :=
  lower_step 74 379 223582 32649 217
    (by decide) prime_74 lower_74_223582 upper_74_590

theorem lower_76_223582 : Lower (oddPrimorial 76) 223582 32217 :=
  lower_step 75 383 223582 32432 215
    (by decide) prime_75 lower_75_223582 upper_75_584

theorem lower_77_223582 : Lower (oddPrimorial 77) 223582 32007 :=
  lower_step 76 389 223582 32217 210
    (by decide) prime_76 lower_76_223582 upper_76_575

theorem lower_78_223582 : Lower (oddPrimorial 78) 223582 31802 :=
  lower_step 77 397 223582 32007 205
    (by decide) prime_77 lower_77_223582 upper_77_564

theorem lower_79_223582 : Lower (oddPrimorial 79) 223582 31597 :=
  lower_step 78 401 223582 31802 205
    (by decide) prime_78 lower_78_223582 upper_78_558

theorem lower_80_223582 : Lower (oddPrimorial 80) 223582 31396 :=
  lower_step 79 409 223582 31597 201
    (by decide) prime_79 lower_79_223582 upper_79_547

theorem lower_81_223582 : Lower (oddPrimorial 81) 223582 31199 :=
  lower_step 80 419 223582 31396 197
    (by decide) prime_80 lower_80_223582 upper_80_534

theorem lower_82_223582 : Lower (oddPrimorial 82) 223582 31003 :=
  lower_step 81 421 223582 31199 196
    (by decide) prime_81 lower_81_223582 upper_81_532

theorem lower_83_223582 : Lower (oddPrimorial 83) 223582 30811 :=
  lower_step 82 431 223582 31003 192
    (by decide) prime_82 lower_82_223582 upper_82_519

theorem lower_84_223582 : Lower (oddPrimorial 84) 223582 30620 :=
  lower_step 83 433 223582 30811 191
    (by decide) prime_83 lower_83_223582 upper_83_517

theorem lower_85_223582 : Lower (oddPrimorial 85) 223582 30431 :=
  lower_step 84 439 223582 30620 189
    (by decide) prime_84 lower_84_223582 upper_84_510

theorem lower_86_223582 : Lower (oddPrimorial 86) 223582 30243 :=
  lower_step 85 443 223582 30431 188
    (by decide) prime_85 lower_85_223582 upper_85_505

theorem lower_87_223582 : Lower (oddPrimorial 87) 223582 30058 :=
  lower_step 86 449 223582 30243 185
    (by decide) prime_86 lower_86_223582 upper_86_498

theorem lower_88_223582 : Lower (oddPrimorial 88) 223582 29874 :=
  lower_step 87 457 223582 30058 184
    (by decide) prime_87 lower_87_223582 upper_87_490

theorem lower_89_223582 : Lower (oddPrimorial 89) 223582 29692 :=
  lower_step 88 461 223582 29874 182
    (by decide) prime_88 lower_88_223582 upper_88_485

theorem lower_90_223582 : Lower (oddPrimorial 90) 223582 29511 :=
  lower_step 89 463 223582 29692 181
    (by decide) prime_89 lower_89_223582 upper_89_483

theorem lower_91_223582 : Lower (oddPrimorial 91) 223582 29331 :=
  lower_step 90 467 223582 29511 180
    (by decide) prime_90 lower_90_223582 upper_90_479

theorem lower_92_223582 : Lower (oddPrimorial 92) 223582 29156 :=
  lower_step 91 479 223582 29331 175
    (by decide) prime_91 lower_91_223582 upper_91_467

theorem lower_93_223582 : Lower (oddPrimorial 93) 223582 28983 :=
  lower_step 92 487 223582 29156 173
    (by decide) prime_92 lower_92_223582 (upper_divisor_mono (oddPrimorial_dvd (show 88 ≤ 92 by decide)) upper_88_460)

theorem lower_94_223582 : Lower (oddPrimorial 94) 223582 28811 :=
  lower_step 93 491 223582 28983 172
    (by decide) prime_93 lower_93_223582 (upper_divisor_mono (oddPrimorial_dvd (show 87 ≤ 93 by decide)) upper_87_456)

theorem lower_95_223582 : Lower (oddPrimorial 95) 223582 28641 :=
  lower_step 94 499 223582 28811 170
    (by decide) prime_94 lower_94_223582 (upper_divisor_mono (oddPrimorial_dvd (show 87 ≤ 94 by decide)) upper_87_449)

theorem lower_96_223582 : Lower (oddPrimorial 96) 223582 28473 :=
  lower_step 95 503 223582 28641 168
    (by decide) prime_95 lower_95_223582 (upper_divisor_mono (oddPrimorial_dvd (show 86 ≤ 95 by decide)) upper_86_445)

theorem lower_97_223582 : Lower (oddPrimorial 97) 223582 28308 :=
  lower_step 96 509 223582 28473 165
    (by decide) prime_96 lower_96_223582 (upper_divisor_mono (oddPrimorial_dvd (show 85 ≤ 96 by decide)) upper_85_440)

theorem lower_98_223582 : Lower (oddPrimorial 98) 223582 28147 :=
  lower_step 97 521 223582 28308 161
    (by decide) prime_97 lower_97_223582 (upper_divisor_mono (oddPrimorial_dvd (show 82 ≤ 97 by decide)) upper_82_430)

theorem lower_99_223582 : Lower (oddPrimorial 99) 223582 27986 :=
  lower_step 98 523 223582 28147 161
    (by decide) prime_98 lower_98_223582 (upper_divisor_mono (oddPrimorial_dvd (show 82 ≤ 98 by decide)) upper_82_428)

theorem lower_100_223582 : Lower (oddPrimorial 100) 223582 27827 :=
  lower_step 99 541 223582 27986 159
    (by decide) prime_99 lower_99_223582 (upper_divisor_mono (oddPrimorial_dvd (show 80 ≤ 99 by decide)) upper_80_414)

theorem lower_101_223582 : Lower (oddPrimorial 101) 223582 27670 :=
  lower_step 100 547 223582 27827 157
    (by decide) prime_100 lower_100_223582 (upper_divisor_mono (oddPrimorial_dvd (show 80 ≤ 100 by decide)) upper_80_409)

theorem lower_102_223582 : Lower (oddPrimorial 102) 223582 27517 :=
  lower_step 101 557 223582 27670 153
    (by decide) prime_101 lower_101_223582 (upper_divisor_mono (oddPrimorial_dvd (show 79 ≤ 101 by decide)) upper_79_402)

theorem lower_103_223582 : Lower (oddPrimorial 103) 223582 27366 :=
  lower_step 102 563 223582 27517 151
    (by decide) prime_102 lower_102_223582 (upper_divisor_mono (oddPrimorial_dvd (show 78 ≤ 102 by decide)) upper_78_398)

theorem lower_104_223582 : Lower (oddPrimorial 104) 223582 27217 :=
  lower_step 103 569 223582 27366 149
    (by decide) prime_103 lower_103_223582 (upper_divisor_mono (oddPrimorial_dvd (show 77 ≤ 103 by decide)) upper_77_393)

theorem lower_105_223582 : Lower (oddPrimorial 105) 223582 27068 :=
  lower_step 104 571 223582 27217 149
    (by decide) prime_104 lower_104_223582 (upper_divisor_mono (oddPrimorial_dvd (show 77 ≤ 104 by decide)) upper_77_392)

theorem lower_106_223582 : Lower (oddPrimorial 106) 223582 26921 :=
  lower_step 105 577 223582 27068 147
    (by decide) prime_105 lower_105_223582 (upper_divisor_mono (oddPrimorial_dvd (show 76 ≤ 105 by decide)) upper_76_388)

theorem lower_107_223582 : Lower (oddPrimorial 107) 223582 26776 :=
  lower_step 106 587 223582 26921 145
    (by decide) prime_106 lower_106_223582 (upper_divisor_mono (oddPrimorial_dvd (show 75 ≤ 106 by decide)) upper_75_381)

theorem lower_108_223582 : Lower (oddPrimorial 108) 223582 26632 :=
  lower_step 107 593 223582 26776 144
    (by decide) prime_107 lower_107_223582 (upper_divisor_mono (oddPrimorial_dvd (show 74 ≤ 107 by decide)) upper_74_378)

theorem lower_109_223582 : Lower (oddPrimorial 109) 223582 26488 :=
  lower_step 108 599 223582 26632 144
    (by decide) prime_108 lower_108_223582 (upper_divisor_mono (oddPrimorial_dvd (show 74 ≤ 108 by decide)) upper_74_374)

theorem lower_110_223582 : Lower (oddPrimorial 110) 223582 26344 :=
  lower_step 109 601 223582 26488 144
    (by decide) prime_109 lower_109_223582 (upper_divisor_mono (oddPrimorial_dvd (show 74 ≤ 109 by decide)) upper_74_373)

theorem lower_111_223582 : Lower (oddPrimorial 111) 223582 26202 :=
  lower_step 110 607 223582 26344 142
    (by decide) prime_110 lower_110_223582 (upper_divisor_mono (oddPrimorial_dvd (show 73 ≤ 110 by decide)) upper_73_369)

theorem lower_112_223582 : Lower (oddPrimorial 112) 223582 26061 :=
  lower_step 111 613 223582 26202 141
    (by decide) prime_111 lower_111_223582 (upper_divisor_mono (oddPrimorial_dvd (show 72 ≤ 111 by decide)) upper_72_365)

theorem lower_113_223582 : Lower (oddPrimorial 113) 223582 25921 :=
  lower_step 112 617 223582 26061 140
    (by decide) prime_112 lower_112_223582 (upper_divisor_mono (oddPrimorial_dvd (show 72 ≤ 112 by decide)) upper_72_363)

theorem lower_114_223582 : Lower (oddPrimorial 114) 223582 25781 :=
  lower_step 113 619 223582 25921 140
    (by decide) prime_113 lower_113_223582 (upper_divisor_mono (oddPrimorial_dvd (show 72 ≤ 113 by decide)) upper_72_362)

theorem lower_115_223582 : Lower (oddPrimorial 115) 223582 25644 :=
  lower_step 114 631 223582 25781 137
    (by decide) prime_114 lower_114_223582 (upper_divisor_mono (oddPrimorial_dvd (show 71 ≤ 114 by decide)) upper_71_355)

theorem lower_116_223582 : Lower (oddPrimorial 116) 223582 25508 :=
  lower_step 115 641 223582 25644 136
    (by decide) prime_115 lower_115_223582 (upper_divisor_mono (oddPrimorial_dvd (show 70 ≤ 115 by decide)) upper_70_349)

theorem lower_117_223582 : Lower (oddPrimorial 117) 223582 25372 :=
  lower_step 116 643 223582 25508 136
    (by decide) prime_116 lower_116_223582 (upper_divisor_mono (oddPrimorial_dvd (show 69 ≤ 116 by decide)) upper_69_348)

theorem lower_118_223582 : Lower (oddPrimorial 118) 223582 25237 :=
  lower_step 117 647 223582 25372 135
    (by decide) prime_117 lower_117_223582 (upper_divisor_mono (oddPrimorial_dvd (show 68 ≤ 117 by decide)) upper_68_346)

theorem lower_119_223582 : Lower (oddPrimorial 119) 223582 25104 :=
  lower_step 118 653 223582 25237 133
    (by decide) prime_118 lower_118_223582 (upper_divisor_mono (oddPrimorial_dvd (show 68 ≤ 118 by decide)) upper_68_343)

theorem lower_120_223582 : Lower (oddPrimorial 120) 223582 24972 :=
  lower_step 119 659 223582 25104 132
    (by decide) prime_119 lower_119_223582 (upper_divisor_mono (oddPrimorial_dvd (show 68 ≤ 119 by decide)) upper_68_340)

theorem lower_121_223582 : Lower (oddPrimorial 121) 223582 24840 :=
  lower_step 120 661 223582 24972 132
    (by decide) prime_120 lower_120_223582 (upper_divisor_mono (oddPrimorial_dvd (show 68 ≤ 120 by decide)) upper_68_339)

theorem lower_122_223582 : Lower (oddPrimorial 122) 223582 24710 :=
  lower_step 121 673 223582 24840 130
    (by decide) prime_121 lower_121_223582 (upper_divisor_mono (oddPrimorial_dvd (show 67 ≤ 121 by decide)) upper_67_333)

theorem lower_123_223582 : Lower (oddPrimorial 123) 223582 24581 :=
  lower_step 122 677 223582 24710 129
    (by decide) prime_122 lower_122_223582 (upper_divisor_mono (oddPrimorial_dvd (show 67 ≤ 122 by decide)) upper_67_331)

theorem lower_124_223582 : Lower (oddPrimorial 124) 223582 24454 :=
  lower_step 123 683 223582 24581 127
    (by decide) prime_123 lower_123_223582 (upper_divisor_mono (oddPrimorial_dvd (show 66 ≤ 123 by decide)) upper_66_328)

theorem lower_125_223582 : Lower (oddPrimorial 125) 223582 24327 :=
  lower_step 124 691 223582 24454 127
    (by decide) prime_124 lower_124_223582 (upper_divisor_mono (oddPrimorial_dvd (show 66 ≤ 124 by decide)) upper_66_324)

theorem lower_126_223582 : Lower (oddPrimorial 126) 223582 24203 :=
  lower_step 125 701 223582 24327 124
    (by decide) prime_125 lower_125_223582 (upper_divisor_mono (oddPrimorial_dvd (show 66 ≤ 125 by decide)) upper_66_319)

theorem lower_127_223582 : Lower (oddPrimorial 127) 223582 24080 :=
  lower_step 126 709 223582 24203 123
    (by decide) prime_126 lower_126_223582 (upper_divisor_mono (oddPrimorial_dvd (show 65 ≤ 126 by decide)) upper_65_316)

theorem lower_128_223582 : Lower (oddPrimorial 128) 223582 23958 :=
  lower_step 127 719 223582 24080 122
    (by decide) prime_127 lower_127_223582 (upper_divisor_mono (oddPrimorial_dvd (show 64 ≤ 127 by decide)) upper_64_311)

theorem lower_129_223582 : Lower (oddPrimorial 129) 223582 23838 :=
  lower_step 128 727 223582 23958 120
    (by decide) prime_128 lower_128_223582 (upper_divisor_mono (oddPrimorial_dvd (show 63 ≤ 128 by decide)) upper_63_308)

theorem lower_130_223582 : Lower (oddPrimorial 130) 223582 23718 :=
  lower_step 129 733 223582 23838 120
    (by decide) prime_129 lower_129_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 129 by decide)) upper_62_306)

theorem lower_131_223582 : Lower (oddPrimorial 131) 223582 23599 :=
  lower_step 130 739 223582 23718 119
    (by decide) prime_130 lower_130_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 130 by decide)) upper_62_303)

theorem lower_132_223582 : Lower (oddPrimorial 132) 223582 23481 :=
  lower_step 131 743 223582 23599 118
    (by decide) prime_131 lower_131_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 131 by decide)) upper_62_301)

theorem lower_133_223582 : Lower (oddPrimorial 133) 223582 23364 :=
  lower_step 132 751 223582 23481 117
    (by decide) prime_132 lower_132_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 132 by decide)) upper_62_298)

theorem lower_134_223582 : Lower (oddPrimorial 134) 223582 23247 :=
  lower_step 133 757 223582 23364 117
    (by decide) prime_133 lower_133_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 133 by decide)) upper_62_296)

theorem lower_135_223582 : Lower (oddPrimorial 135) 223582 23131 :=
  lower_step 134 761 223582 23247 116
    (by decide) prime_134 lower_134_223582 (upper_divisor_mono (oddPrimorial_dvd (show 62 ≤ 134 by decide)) upper_62_294)

theorem lower_136_223582 : Lower (oddPrimorial 136) 223582 23016 :=
  lower_step 135 769 223582 23131 115
    (by decide) prime_135 lower_135_223582 (upper_divisor_mono (oddPrimorial_dvd (show 61 ≤ 135 by decide)) upper_61_291)

theorem lower_137_223582 : Lower (oddPrimorial 137) 223582 22902 :=
  lower_step 136 773 223582 23016 114
    (by decide) prime_136 lower_136_223582 (upper_divisor_mono (oddPrimorial_dvd (show 61 ≤ 136 by decide)) upper_61_290)

theorem lower_138_223582 : Lower (oddPrimorial 138) 223582 22789 :=
  lower_step 137 787 223582 22902 113
    (by decide) prime_137 lower_137_223582 (upper_divisor_mono (oddPrimorial_dvd (show 61 ≤ 137 by decide)) upper_61_285)

theorem lower_139_223582 : Lower (oddPrimorial 139) 223582 22677 :=
  lower_step 138 797 223582 22789 112
    (by decide) prime_138 lower_138_223582 (upper_divisor_mono (oddPrimorial_dvd (show 60 ≤ 138 by decide)) upper_60_281)

theorem lower_140_223582 : Lower (oddPrimorial 140) 223582 22567 :=
  lower_step 139 809 223582 22677 110
    (by decide) prime_139 lower_139_223582 (upper_divisor_mono (oddPrimorial_dvd (show 59 ≤ 139 by decide)) upper_59_277)

theorem lower_141_223582 : Lower (oddPrimorial 141) 223582 22457 :=
  lower_step 140 811 223582 22567 110
    (by decide) prime_140 lower_140_223582 (upper_divisor_mono (oddPrimorial_dvd (show 58 ≤ 140 by decide)) upper_58_276)

theorem lower_142_223582 : Lower (oddPrimorial 142) 223582 22348 :=
  lower_step 141 821 223582 22457 109
    (by decide) prime_141 lower_141_223582 (upper_divisor_mono (oddPrimorial_dvd (show 58 ≤ 141 by decide)) upper_58_273)

theorem lower_143_223582 : Lower (oddPrimorial 143) 223582 22239 :=
  lower_step 142 823 223582 22348 109
    (by decide) prime_142 lower_142_223582 (upper_divisor_mono (oddPrimorial_dvd (show 58 ≤ 142 by decide)) upper_58_272)

theorem lower_144_223582 : Lower (oddPrimorial 144) 223582 22130 :=
  lower_step 143 827 223582 22239 109
    (by decide) prime_143 lower_143_223582 (upper_divisor_mono (oddPrimorial_dvd (show 58 ≤ 143 by decide)) upper_58_271)

theorem lower_145_223582 : Lower (oddPrimorial 145) 223582 22022 :=
  lower_step 144 829 223582 22130 108
    (by decide) prime_144 lower_144_223582 (upper_divisor_mono (oddPrimorial_dvd (show 57 ≤ 144 by decide)) upper_57_270)

theorem lower_146_223582 : Lower (oddPrimorial 146) 223582 21916 :=
  lower_step 145 839 223582 22022 106
    (by decide) prime_145 lower_145_223582 (upper_divisor_mono (oddPrimorial_dvd (show 56 ≤ 145 by decide)) upper_56_267)

theorem lower_147_223582 : Lower (oddPrimorial 147) 223582 21811 :=
  lower_step 146 853 223582 21916 105
    (by decide) prime_146 lower_146_223582 (upper_divisor_mono (oddPrimorial_dvd (show 56 ≤ 146 by decide)) upper_56_263)

theorem lower_148_223582 : Lower (oddPrimorial 148) 223582 21707 :=
  lower_step 147 857 223582 21811 104
    (by decide) prime_147 lower_147_223582 (upper_divisor_mono (oddPrimorial_dvd (show 55 ≤ 147 by decide)) upper_55_261)

theorem lower_149_223582 : Lower (oddPrimorial 149) 223582 21603 :=
  lower_step 148 859 223582 21707 104
    (by decide) prime_148 lower_148_223582 (upper_divisor_mono (oddPrimorial_dvd (show 55 ≤ 148 by decide)) upper_55_261)

theorem lower_150_223582 : Lower (oddPrimorial 150) 223582 21499 :=
  lower_step 149 863 223582 21603 104
    (by decide) prime_149 lower_149_223582 (upper_divisor_mono (oddPrimorial_dvd (show 55 ≤ 149 by decide)) upper_55_260)

theorem lower_151_223582 : Lower (oddPrimorial 151) 223582 21397 :=
  lower_step 150 877 223582 21499 102
    (by decide) prime_150 lower_150_223582 (upper_divisor_mono (oddPrimorial_dvd (show 54 ≤ 150 by decide)) upper_54_255)

theorem lower_152_223582 : Lower (oddPrimorial 152) 223582 21294 :=
  lower_step 151 881 223582 21397 103
    (by decide) prime_151 lower_151_223582 (upper_divisor_mono (oddPrimorial_dvd (show 54 ≤ 151 by decide)) upper_54_254)

theorem lower_153_223582 : Lower (oddPrimorial 153) 223582 21191 :=
  lower_step 152 883 223582 21294 103
    (by decide) prime_152 lower_152_223582 (upper_divisor_mono (oddPrimorial_dvd (show 54 ≤ 152 by decide)) upper_54_254)

theorem lower_154_223582 : Lower (oddPrimorial 154) 223582 21089 :=
  lower_step 153 887 223582 21191 102
    (by decide) prime_153 lower_153_223582 (upper_divisor_mono (oddPrimorial_dvd (show 54 ≤ 153 by decide)) upper_54_253)

theorem lower_155_223582 : Lower (oddPrimorial 155) 223582 20989 :=
  lower_step 154 907 223582 21089 100
    (by decide) prime_154 lower_154_223582 (upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 154 by decide)) upper_53_247)

theorem lower_156_223582 : Lower (oddPrimorial 156) 223582 20890 :=
  lower_step 155 911 223582 20989 99
    (by decide) prime_155 lower_155_223582 (upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 155 by decide)) upper_53_246)

theorem lower_157_223582 : Lower (oddPrimorial 157) 223582 20792 :=
  lower_step 156 919 223582 20890 98
    (by decide) prime_156 lower_156_223582 (upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 156 by decide)) upper_53_244)

theorem lower_158_223582 : Lower (oddPrimorial 158) 223582 20694 :=
  lower_step 157 929 223582 20792 98
    (by decide) prime_157 lower_157_223582 (upper_divisor_mono (oddPrimorial_dvd (show 53 ≤ 157 by decide)) upper_53_241)

theorem lower_159_223582 : Lower (oddPrimorial 159) 223582 20597 :=
  lower_step 158 937 223582 20694 97
    (by decide) prime_158 lower_158_223582 (upper_divisor_mono (oddPrimorial_dvd (show 52 ≤ 158 by decide)) upper_52_239)

theorem lower_160_223582 : Lower (oddPrimorial 160) 223582 20501 :=
  lower_step 159 941 223582 20597 96
    (by decide) prime_159 lower_159_223582 (upper_divisor_mono (oddPrimorial_dvd (show 51 ≤ 159 by decide)) upper_51_238)

theorem lower_161_223582 : Lower (oddPrimorial 161) 223582 20405 :=
  lower_step 160 947 223582 20501 96
    (by decide) prime_160 lower_160_223582 (upper_divisor_mono (oddPrimorial_dvd (show 51 ≤ 160 by decide)) upper_51_237)

theorem lower_162_223582 : Lower (oddPrimorial 162) 223582 20310 :=
  lower_step 161 953 223582 20405 95
    (by decide) prime_161 lower_161_223582 (upper_divisor_mono (oddPrimorial_dvd (show 51 ≤ 161 by decide)) upper_51_235)

theorem lower_163_223582 : Lower (oddPrimorial 163) 223582 20215 :=
  lower_step 162 967 223582 20310 95
    (by decide) prime_162 lower_162_223582 (upper_divisor_mono (oddPrimorial_dvd (show 50 ≤ 162 by decide)) upper_50_232)

theorem lower_164_223582 : Lower (oddPrimorial 164) 223582 20121 :=
  lower_step 163 971 223582 20215 94
    (by decide) prime_163 lower_163_223582 (upper_divisor_mono (oddPrimorial_dvd (show 50 ≤ 163 by decide)) upper_50_231)

theorem lower_165_223582 : Lower (oddPrimorial 165) 223582 20027 :=
  lower_step 164 977 223582 20121 94
    (by decide) prime_164 lower_164_223582 (upper_divisor_mono (oddPrimorial_dvd (show 50 ≤ 164 by decide)) upper_50_229)

theorem lower_166_223582 : Lower (oddPrimorial 166) 223582 19934 :=
  lower_step 165 983 223582 20027 93
    (by decide) prime_165 lower_165_223582 (upper_divisor_mono (oddPrimorial_dvd (show 49 ≤ 165 by decide)) upper_49_228)

theorem lower_167_223582 : Lower (oddPrimorial 167) 223582 19842 :=
  lower_step 166 991 223582 19934 92
    (by decide) prime_166 lower_166_223582 (upper_divisor_mono (oddPrimorial_dvd (show 48 ≤ 166 by decide)) upper_48_226)

theorem lower_168_223582 : Lower (oddPrimorial 168) 223582 19751 :=
  lower_step 167 997 223582 19842 91
    (by decide) prime_167 lower_167_223582 (upper_divisor_mono (oddPrimorial_dvd (show 48 ≤ 167 by decide)) upper_48_225)

theorem lower_169_223582 : Lower (oddPrimorial 169) 223582 19661 :=
  lower_step 168 1009 223582 19751 90
    (by decide) prime_168 lower_168_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 168 by decide)) upper_47_222)

theorem lower_170_223582 : Lower (oddPrimorial 170) 223582 19571 :=
  lower_step 169 1013 223582 19661 90
    (by decide) prime_169 lower_169_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 169 by decide)) upper_47_221)

theorem lower_171_223582 : Lower (oddPrimorial 171) 223582 19482 :=
  lower_step 170 1019 223582 19571 89
    (by decide) prime_170 lower_170_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 170 by decide)) upper_47_220)

theorem lower_172_223582 : Lower (oddPrimorial 172) 223582 19392 :=
  lower_step 171 1021 223582 19482 90
    (by decide) prime_171 lower_171_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 171 by decide)) upper_47_219)

theorem lower_173_223582 : Lower (oddPrimorial 173) 223582 19303 :=
  lower_step 172 1031 223582 19392 89
    (by decide) prime_172 lower_172_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 172 by decide)) upper_47_217)

theorem lower_174_223582 : Lower (oddPrimorial 174) 223582 19214 :=
  lower_step 173 1033 223582 19303 89
    (by decide) prime_173 lower_173_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 173 by decide)) upper_47_217)

theorem lower_175_223582 : Lower (oddPrimorial 175) 223582 19126 :=
  lower_step 174 1039 223582 19214 88
    (by decide) prime_174 lower_174_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 174 by decide)) upper_47_216)

theorem lower_176_223582 : Lower (oddPrimorial 176) 223582 19039 :=
  lower_step 175 1049 223582 19126 87
    (by decide) prime_175 lower_175_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 175 by decide)) upper_47_214)

theorem lower_177_223582 : Lower (oddPrimorial 177) 223582 18953 :=
  lower_step 176 1051 223582 19039 86
    (by decide) prime_176 lower_176_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 176 by decide)) upper_47_213)

theorem lower_178_223582 : Lower (oddPrimorial 178) 223582 18868 :=
  lower_step 177 1061 223582 18953 85
    (by decide) prime_177 lower_177_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 177 by decide)) upper_47_211)

theorem lower_179_223582 : Lower (oddPrimorial 179) 223582 18783 :=
  lower_step 178 1063 223582 18868 85
    (by decide) prime_178 lower_178_223582 (upper_divisor_mono (oddPrimorial_dvd (show 47 ≤ 178 by decide)) upper_47_211)

theorem lower_180_223582 : Lower (oddPrimorial 180) 223582 18699 :=
  lower_step 179 1069 223582 18783 84
    (by decide) prime_179 lower_179_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 179 by decide)) upper_46_210)

theorem lower_181_223582 : Lower (oddPrimorial 181) 223582 18615 :=
  lower_step 180 1087 223582 18699 84
    (by decide) prime_180 lower_180_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 180 by decide)) upper_46_206)

theorem lower_182_223582 : Lower (oddPrimorial 182) 223582 18532 :=
  lower_step 181 1091 223582 18615 83
    (by decide) prime_181 lower_181_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 181 by decide)) upper_46_205)

theorem lower_183_223582 : Lower (oddPrimorial 183) 223582 18449 :=
  lower_step 182 1093 223582 18532 83
    (by decide) prime_182 lower_182_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 182 by decide)) upper_46_205)

theorem lower_184_223582 : Lower (oddPrimorial 184) 223582 18366 :=
  lower_step 183 1097 223582 18449 83
    (by decide) prime_183 lower_183_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 183 by decide)) upper_46_204)

theorem lower_185_223582 : Lower (oddPrimorial 185) 223582 18284 :=
  lower_step 184 1103 223582 18366 82
    (by decide) prime_184 lower_184_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 184 by decide)) upper_46_203)

theorem lower_186_223582 : Lower (oddPrimorial 186) 223582 18202 :=
  lower_step 185 1109 223582 18284 82
    (by decide) prime_185 lower_185_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 185 by decide)) upper_46_202)

theorem lower_187_223582 : Lower (oddPrimorial 187) 223582 18120 :=
  lower_step 186 1117 223582 18202 82
    (by decide) prime_186 lower_186_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 186 by decide)) upper_46_201)

theorem lower_188_223582 : Lower (oddPrimorial 188) 223582 18038 :=
  lower_step 187 1123 223582 18120 82
    (by decide) prime_187 lower_187_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 187 by decide)) upper_46_200)

theorem lower_189_223582 : Lower (oddPrimorial 189) 223582 17957 :=
  lower_step 188 1129 223582 18038 81
    (by decide) prime_188 lower_188_223582 (upper_divisor_mono (oddPrimorial_dvd (show 46 ≤ 188 by decide)) upper_46_199)

theorem lower_190_223582 : Lower (oddPrimorial 190) 223582 17878 :=
  lower_step 189 1151 223582 17957 79
    (by decide) prime_189 lower_189_223582 (upper_divisor_mono (oddPrimorial_dvd (show 44 ≤ 189 by decide)) upper_44_195)

theorem lower_191_223582 : Lower (oddPrimorial 191) 223582 17798 :=
  lower_step 190 1153 223582 17878 80
    (by decide) prime_190 lower_190_223582 (upper_divisor_mono (oddPrimorial_dvd (show 44 ≤ 190 by decide)) upper_44_194)

theorem lower_192_223582 : Lower (oddPrimorial 192) 223582 17718 :=
  lower_step 191 1163 223582 17798 80
    (by decide) prime_191 lower_191_223582 (upper_divisor_mono (oddPrimorial_dvd (show 44 ≤ 191 by decide)) upper_44_193)

theorem lower_193_223582 : Lower (oddPrimorial 193) 223582 17639 :=
  lower_step 192 1171 223582 17718 79
    (by decide) prime_192 lower_192_223582 (upper_divisor_mono (oddPrimorial_dvd (show 43 ≤ 192 by decide)) upper_43_191)

theorem lower_194_223582 : Lower (oddPrimorial 194) 223582 17561 :=
  lower_step 193 1181 223582 17639 78
    (by decide) prime_193 lower_193_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 193 by decide)) upper_42_190)

theorem lower_195_223582 : Lower (oddPrimorial 195) 223582 17483 :=
  lower_step 194 1187 223582 17561 78
    (by decide) prime_194 lower_194_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 194 by decide)) upper_42_189)

theorem lower_196_223582 : Lower (oddPrimorial 196) 223582 17406 :=
  lower_step 195 1193 223582 17483 77
    (by decide) prime_195 lower_195_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 195 by decide)) upper_42_188)

theorem lower_197_223582 : Lower (oddPrimorial 197) 223582 17329 :=
  lower_step 196 1201 223582 17406 77
    (by decide) prime_196 lower_196_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 196 by decide)) upper_42_187)

theorem lower_198_223582 : Lower (oddPrimorial 198) 223582 17252 :=
  lower_step 197 1213 223582 17329 77
    (by decide) prime_197 lower_197_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 197 by decide)) upper_42_185)

theorem lower_199_223582 : Lower (oddPrimorial 199) 223582 17175 :=
  lower_step 198 1217 223582 17252 77
    (by decide) prime_198 lower_198_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 198 by decide)) upper_42_184)

theorem lower_200_223582 : Lower (oddPrimorial 200) 223582 17099 :=
  lower_step 199 1223 223582 17175 76
    (by decide) prime_199 lower_199_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 199 by decide)) upper_42_183)

theorem lower_201_223582 : Lower (oddPrimorial 201) 223582 17023 :=
  lower_step 200 1229 223582 17099 76
    (by decide) prime_200 lower_200_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 200 by decide)) upper_42_182)

theorem lower_202_223582 : Lower (oddPrimorial 202) 223582 16947 :=
  lower_step 201 1231 223582 17023 76
    (by decide) prime_201 lower_201_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 201 by decide)) upper_42_182)

theorem lower_203_223582 : Lower (oddPrimorial 203) 223582 16871 :=
  lower_step 202 1237 223582 16947 76
    (by decide) prime_202 lower_202_223582 (upper_divisor_mono (oddPrimorial_dvd (show 42 ≤ 202 by decide)) upper_42_181)

theorem lower_204_223582 : Lower (oddPrimorial 204) 223582 16795 :=
  lower_step 203 1249 223582 16871 76
    (by decide) prime_203 lower_203_223582 (upper_divisor_mono (oddPrimorial_dvd (show 41 ≤ 203 by decide)) upper_41_180)

theorem lower_205_223582 : Lower (oddPrimorial 205) 223582 16720 :=
  lower_step 204 1259 223582 16795 75
    (by decide) prime_204 lower_204_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 204 by decide)) upper_40_178)

theorem lower_206_223582 : Lower (oddPrimorial 206) 223582 16646 :=
  lower_step 205 1277 223582 16720 74
    (by decide) prime_205 lower_205_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 205 by decide)) upper_40_176)

theorem lower_207_223582 : Lower (oddPrimorial 207) 223582 16573 :=
  lower_step 206 1279 223582 16646 73
    (by decide) prime_206 lower_206_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 206 by decide)) upper_40_175)

theorem lower_208_223582 : Lower (oddPrimorial 208) 223582 16500 :=
  lower_step 207 1283 223582 16573 73
    (by decide) prime_207 lower_207_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 207 by decide)) upper_40_175)

theorem lower_209_223582 : Lower (oddPrimorial 209) 223582 16427 :=
  lower_step 208 1289 223582 16500 73
    (by decide) prime_208 lower_208_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 208 by decide)) upper_40_174)

theorem lower_210_223582 : Lower (oddPrimorial 210) 223582 16354 :=
  lower_step 209 1291 223582 16427 73
    (by decide) prime_209 lower_209_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 209 by decide)) upper_40_174)

theorem lower_211_223582 : Lower (oddPrimorial 211) 223582 16281 :=
  lower_step 210 1297 223582 16354 73
    (by decide) prime_210 lower_210_223582 (upper_divisor_mono (oddPrimorial_dvd (show 40 ≤ 210 by decide)) upper_40_173)

theorem lower_212_223582 : Lower (oddPrimorial 212) 223582 16209 :=
  lower_step 211 1301 223582 16281 72
    (by decide) prime_211 lower_211_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 211 by decide)) upper_39_172)

theorem lower_213_223582 : Lower (oddPrimorial 213) 223582 16137 :=
  lower_step 212 1303 223582 16209 72
    (by decide) prime_212 lower_212_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 212 by decide)) upper_39_172)

theorem lower_214_223582 : Lower (oddPrimorial 214) 223582 16065 :=
  lower_step 213 1307 223582 16137 72
    (by decide) prime_213 lower_213_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 213 by decide)) upper_39_172)

theorem lower_215_223582 : Lower (oddPrimorial 215) 223582 15994 :=
  lower_step 214 1319 223582 16065 71
    (by decide) prime_214 lower_214_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 214 by decide)) upper_39_170)

theorem lower_216_223582 : Lower (oddPrimorial 216) 223582 15923 :=
  lower_step 215 1321 223582 15994 71
    (by decide) prime_215 lower_215_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 215 by decide)) upper_39_170)

theorem lower_217_223582 : Lower (oddPrimorial 217) 223582 15852 :=
  lower_step 216 1327 223582 15923 71
    (by decide) prime_216 lower_216_223582 (upper_divisor_mono (oddPrimorial_dvd (show 39 ≤ 216 by decide)) upper_39_169)

theorem lower_218_223582 : Lower (oddPrimorial 218) 223582 15783 :=
  lower_step 217 1361 223582 15852 69
    (by decide) prime_217 lower_217_223582 (upper_divisor_mono (oddPrimorial_dvd (show 38 ≤ 217 by decide)) upper_38_165)

theorem lower_219_223582 : Lower (oddPrimorial 219) 223582 15713 :=
  lower_step 218 1367 223582 15783 70
    (by decide) prime_218 lower_218_223582 (upper_divisor_mono (oddPrimorial_dvd (show 38 ≤ 218 by decide)) upper_38_164)

theorem lower_220_223582 : Lower (oddPrimorial 220) 223582 15644 :=
  lower_step 219 1373 223582 15713 69
    (by decide) prime_219 lower_219_223582 (upper_divisor_mono (oddPrimorial_dvd (show 38 ≤ 219 by decide)) upper_38_163)

theorem lower_221_223582 : Lower (oddPrimorial 221) 223582 15576 :=
  lower_step 220 1381 223582 15644 68
    (by decide) prime_220 lower_220_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 220 by decide)) upper_37_162)

theorem lower_222_223582 : Lower (oddPrimorial 222) 223582 15508 :=
  lower_step 221 1399 223582 15576 68
    (by decide) prime_221 lower_221_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 221 by decide)) upper_37_160)

theorem lower_223_223582 : Lower (oddPrimorial 223) 223582 15441 :=
  lower_step 222 1409 223582 15508 67
    (by decide) prime_222 lower_222_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 222 by decide)) upper_37_159)

theorem lower_224_223582 : Lower (oddPrimorial 224) 223582 15374 :=
  lower_step 223 1423 223582 15441 67
    (by decide) prime_223 lower_223_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 223 by decide)) upper_37_158)

theorem lower_225_223582 : Lower (oddPrimorial 225) 223582 15307 :=
  lower_step 224 1427 223582 15374 67
    (by decide) prime_224 lower_224_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 224 by decide)) upper_37_157)

theorem lower_226_223582 : Lower (oddPrimorial 226) 223582 15240 :=
  lower_step 225 1429 223582 15307 67
    (by decide) prime_225 lower_225_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 225 by decide)) upper_37_157)

theorem lower_227_223582 : Lower (oddPrimorial 227) 223582 15173 :=
  lower_step 226 1433 223582 15240 67
    (by decide) prime_226 lower_226_223582 (upper_divisor_mono (oddPrimorial_dvd (show 37 ≤ 226 by decide)) upper_37_157)

theorem lower_228_223582 : Lower (oddPrimorial 228) 223582 15107 :=
  lower_step 227 1439 223582 15173 66
    (by decide) prime_227 lower_227_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 227 by decide)) upper_36_156)

theorem lower_229_223582 : Lower (oddPrimorial 229) 223582 15041 :=
  lower_step 228 1447 223582 15107 66
    (by decide) prime_228 lower_228_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 228 by decide)) upper_36_155)

theorem lower_230_223582 : Lower (oddPrimorial 230) 223582 14975 :=
  lower_step 229 1451 223582 15041 66
    (by decide) prime_229 lower_229_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 229 by decide)) upper_36_155)

theorem lower_231_223582 : Lower (oddPrimorial 231) 223582 14910 :=
  lower_step 230 1453 223582 14975 65
    (by decide) prime_230 lower_230_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 230 by decide)) upper_36_154)

theorem lower_232_223582 : Lower (oddPrimorial 232) 223582 14845 :=
  lower_step 231 1459 223582 14910 65
    (by decide) prime_231 lower_231_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 231 by decide)) upper_36_154)

theorem lower_233_223582 : Lower (oddPrimorial 233) 223582 14780 :=
  lower_step 232 1471 223582 14845 65
    (by decide) prime_232 lower_232_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 232 by decide)) upper_36_152)

theorem lower_234_223582 : Lower (oddPrimorial 234) 223582 14715 :=
  lower_step 233 1481 223582 14780 65
    (by decide) prime_233 lower_233_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 233 by decide)) upper_36_151)

theorem lower_235_223582 : Lower (oddPrimorial 235) 223582 14650 :=
  lower_step 234 1483 223582 14715 65
    (by decide) prime_234 lower_234_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 234 by decide)) upper_36_151)

theorem lower_236_223582 : Lower (oddPrimorial 236) 223582 14585 :=
  lower_step 235 1487 223582 14650 65
    (by decide) prime_235 lower_235_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 235 by decide)) upper_36_151)

theorem lower_237_223582 : Lower (oddPrimorial 237) 223582 14520 :=
  lower_step 236 1489 223582 14585 65
    (by decide) prime_236 lower_236_223582 (upper_divisor_mono (oddPrimorial_dvd (show 36 ≤ 236 by decide)) upper_36_151)

theorem lower_238_223582 : Lower (oddPrimorial 238) 223582 14456 :=
  lower_step 237 1493 223582 14520 64
    (by decide) prime_237 lower_237_223582 (upper_divisor_mono (oddPrimorial_dvd (show 35 ≤ 237 by decide)) upper_35_150)

theorem lower_239_223582 : Lower (oddPrimorial 239) 223582 14392 :=
  lower_step 238 1499 223582 14456 64
    (by decide) prime_238 lower_238_223582 (upper_divisor_mono (oddPrimorial_dvd (show 35 ≤ 238 by decide)) upper_35_150)

theorem lower_240_223582 : Lower (oddPrimorial 240) 223582 14329 :=
  lower_step 239 1511 223582 14392 63
    (by decide) prime_239 lower_239_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 239 by decide)) upper_34_148)

theorem lower_241_223582 : Lower (oddPrimorial 241) 223582 14267 :=
  lower_step 240 1523 223582 14329 62
    (by decide) prime_240 lower_240_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 240 by decide)) upper_34_147)

theorem lower_242_223582 : Lower (oddPrimorial 242) 223582 14205 :=
  lower_step 241 1531 223582 14267 62
    (by decide) prime_241 lower_241_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 241 by decide)) upper_34_147)

theorem lower_243_223582 : Lower (oddPrimorial 243) 223582 14143 :=
  lower_step 242 1543 223582 14205 62
    (by decide) prime_242 lower_242_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 242 by decide)) upper_34_145)

theorem lower_244_223582 : Lower (oddPrimorial 244) 223582 14081 :=
  lower_step 243 1549 223582 14143 62
    (by decide) prime_243 lower_243_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 243 by decide)) upper_34_145)

theorem lower_245_223582 : Lower (oddPrimorial 245) 223582 14020 :=
  lower_step 244 1553 223582 14081 61
    (by decide) prime_244 lower_244_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 244 by decide)) upper_34_144)

theorem lower_246_223582 : Lower (oddPrimorial 246) 223582 13959 :=
  lower_step 245 1559 223582 14020 61
    (by decide) prime_245 lower_245_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 245 by decide)) upper_34_144)

theorem lower_247_223582 : Lower (oddPrimorial 247) 223582 13898 :=
  lower_step 246 1567 223582 13959 61
    (by decide) prime_246 lower_246_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 246 by decide)) upper_34_143)

theorem lower_248_223582 : Lower (oddPrimorial 248) 223582 13837 :=
  lower_step 247 1571 223582 13898 61
    (by decide) prime_247 lower_247_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 247 by decide)) upper_34_143)

theorem lower_249_223582 : Lower (oddPrimorial 249) 223582 13775 :=
  lower_step 248 1579 223582 13837 62
    (by decide) prime_248 lower_248_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 248 by decide)) upper_34_142)

theorem lower_250_223582 : Lower (oddPrimorial 250) 223582 13713 :=
  lower_step 249 1583 223582 13775 62
    (by decide) prime_249 lower_249_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 249 by decide)) upper_34_142)

theorem lower_251_223582 : Lower (oddPrimorial 251) 223582 13652 :=
  lower_step 250 1597 223582 13713 61
    (by decide) prime_250 lower_250_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 250 by decide)) upper_34_141)

theorem lower_252_223582 : Lower (oddPrimorial 252) 223582 13591 :=
  lower_step 251 1601 223582 13652 61
    (by decide) prime_251 lower_251_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 251 by decide)) upper_34_140)

theorem lower_253_223582 : Lower (oddPrimorial 253) 223582 13530 :=
  lower_step 252 1607 223582 13591 61
    (by decide) prime_252 lower_252_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 252 by decide)) upper_34_140)

theorem lower_254_223582 : Lower (oddPrimorial 254) 223582 13470 :=
  lower_step 253 1609 223582 13530 60
    (by decide) prime_253 lower_253_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 253 by decide)) upper_34_139)

theorem lower_255_223582 : Lower (oddPrimorial 255) 223582 13410 :=
  lower_step 254 1613 223582 13470 60
    (by decide) prime_254 lower_254_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 254 by decide)) upper_34_139)

theorem lower_256_223582 : Lower (oddPrimorial 256) 223582 13350 :=
  lower_step 255 1619 223582 13410 60
    (by decide) prime_255 lower_255_223582 (upper_divisor_mono (oddPrimorial_dvd (show 34 ≤ 255 by decide)) upper_34_139)

theorem lower_257_223582 : Lower (oddPrimorial 257) 223582 13290 :=
  lower_step 256 1621 223582 13350 60
    (by decide) prime_256 lower_256_223582 (upper_divisor_mono (oddPrimorial_dvd (show 33 ≤ 256 by decide)) upper_33_138)

theorem lower_258_223582 : Lower (oddPrimorial 258) 223582 13230 :=
  lower_step 257 1627 223582 13290 60
    (by decide) prime_257 lower_257_223582 (upper_divisor_mono (oddPrimorial_dvd (show 33 ≤ 257 by decide)) upper_33_138)

theorem lower_259_223582 : Lower (oddPrimorial 259) 223582 13170 :=
  lower_step 258 1637 223582 13230 60
    (by decide) prime_258 lower_258_223582 (upper_divisor_mono (oddPrimorial_dvd (show 33 ≤ 258 by decide)) upper_33_137)

theorem lower_260_223582 : Lower (oddPrimorial 260) 223582 13112 :=
  lower_step 259 1657 223582 13170 58
    (by decide) prime_259 lower_259_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 259 by decide)) upper_32_135)

theorem lower_261_223582 : Lower (oddPrimorial 261) 223582 13054 :=
  lower_step 260 1663 223582 13112 58
    (by decide) prime_260 lower_260_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 260 by decide)) upper_32_135)

theorem lower_262_223582 : Lower (oddPrimorial 262) 223582 12996 :=
  lower_step 261 1667 223582 13054 58
    (by decide) prime_261 lower_261_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 261 by decide)) upper_32_135)

theorem lower_263_223582 : Lower (oddPrimorial 263) 223582 12938 :=
  lower_step 262 1669 223582 12996 58
    (by decide) prime_262 lower_262_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 262 by decide)) upper_32_134)

theorem lower_264_223582 : Lower (oddPrimorial 264) 223582 12881 :=
  lower_step 263 1693 223582 12938 57
    (by decide) prime_263 lower_263_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 263 by decide)) upper_32_133)

theorem lower_265_223582 : Lower (oddPrimorial 265) 223582 12824 :=
  lower_step 264 1697 223582 12881 57
    (by decide) prime_264 lower_264_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 264 by decide)) upper_32_132)

theorem lower_266_223582 : Lower (oddPrimorial 266) 223582 12767 :=
  lower_step 265 1699 223582 12824 57
    (by decide) prime_265 lower_265_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 265 by decide)) upper_32_132)

theorem lower_267_223582 : Lower (oddPrimorial 267) 223582 12709 :=
  lower_step 266 1709 223582 12767 58
    (by decide) prime_266 lower_266_223582 (upper_divisor_mono (oddPrimorial_dvd (show 32 ≤ 266 by decide)) upper_32_131)

theorem lower_268_223582 : Lower (oddPrimorial 268) 223582 12652 :=
  lower_step 267 1721 223582 12709 57
    (by decide) prime_267 lower_267_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 267 by decide)) upper_31_130)

theorem lower_269_223582 : Lower (oddPrimorial 269) 223582 12595 :=
  lower_step 268 1723 223582 12652 57
    (by decide) prime_268 lower_268_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 268 by decide)) upper_31_130)

theorem lower_270_223582 : Lower (oddPrimorial 270) 223582 12538 :=
  lower_step 269 1733 223582 12595 57
    (by decide) prime_269 lower_269_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 269 by decide)) upper_31_130)

theorem lower_271_223582 : Lower (oddPrimorial 271) 223582 12482 :=
  lower_step 270 1741 223582 12538 56
    (by decide) prime_270 lower_270_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 270 by decide)) upper_31_129)

theorem lower_272_223582 : Lower (oddPrimorial 272) 223582 12426 :=
  lower_step 271 1747 223582 12482 56
    (by decide) prime_271 lower_271_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 271 by decide)) upper_31_128)

theorem lower_273_223582 : Lower (oddPrimorial 273) 223582 12370 :=
  lower_step 272 1753 223582 12426 56
    (by decide) prime_272 lower_272_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 272 by decide)) upper_31_128)

theorem lower_274_223582 : Lower (oddPrimorial 274) 223582 12314 :=
  lower_step 273 1759 223582 12370 56
    (by decide) prime_273 lower_273_223582 (upper_divisor_mono (oddPrimorial_dvd (show 31 ≤ 273 by decide)) upper_31_128)

theorem lower_275_223582 : Lower (oddPrimorial 275) 223582 12259 :=
  lower_step 274 1777 223582 12314 55
    (by decide) prime_274 lower_274_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 274 by decide)) upper_30_126)

theorem lower_276_223582 : Lower (oddPrimorial 276) 223582 12204 :=
  lower_step 275 1783 223582 12259 55
    (by decide) prime_275 lower_275_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 275 by decide)) upper_30_126)

theorem lower_277_223582 : Lower (oddPrimorial 277) 223582 12149 :=
  lower_step 276 1787 223582 12204 55
    (by decide) prime_276 lower_276_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 276 by decide)) upper_30_126)

theorem lower_278_223582 : Lower (oddPrimorial 278) 223582 12094 :=
  lower_step 277 1789 223582 12149 55
    (by decide) prime_277 lower_277_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 277 by decide)) upper_30_125)

theorem lower_279_223582 : Lower (oddPrimorial 279) 223582 12039 :=
  lower_step 278 1801 223582 12094 55
    (by decide) prime_278 lower_278_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 278 by decide)) upper_30_125)

theorem lower_280_223582 : Lower (oddPrimorial 280) 223582 11984 :=
  lower_step 279 1811 223582 12039 55
    (by decide) prime_279 lower_279_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 279 by decide)) upper_30_124)

theorem lower_281_223582 : Lower (oddPrimorial 281) 223582 11930 :=
  lower_step 280 1823 223582 11984 54
    (by decide) prime_280 lower_280_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 280 by decide)) upper_30_123)

theorem lower_282_223582 : Lower (oddPrimorial 282) 223582 11876 :=
  lower_step 281 1831 223582 11930 54
    (by decide) prime_281 lower_281_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 281 by decide)) upper_30_123)

theorem lower_283_223582 : Lower (oddPrimorial 283) 223582 11822 :=
  lower_step 282 1847 223582 11876 54
    (by decide) prime_282 lower_282_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 282 by decide)) upper_30_122)

theorem lower_284_223582 : Lower (oddPrimorial 284) 223582 11769 :=
  lower_step 283 1861 223582 11822 53
    (by decide) prime_283 lower_283_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 283 by decide)) upper_30_121)

theorem lower_285_223582 : Lower (oddPrimorial 285) 223582 11716 :=
  lower_step 284 1867 223582 11769 53
    (by decide) prime_284 lower_284_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 284 by decide)) upper_30_120)

theorem lower_286_223582 : Lower (oddPrimorial 286) 223582 11663 :=
  lower_step 285 1871 223582 11716 53
    (by decide) prime_285 lower_285_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 285 by decide)) upper_30_120)

theorem lower_287_223582 : Lower (oddPrimorial 287) 223582 11610 :=
  lower_step 286 1873 223582 11663 53
    (by decide) prime_286 lower_286_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 286 by decide)) upper_30_120)

theorem lower_288_223582 : Lower (oddPrimorial 288) 223582 11557 :=
  lower_step 287 1877 223582 11610 53
    (by decide) prime_287 lower_287_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 287 by decide)) upper_30_120)

theorem lower_289_223582 : Lower (oddPrimorial 289) 223582 11504 :=
  lower_step 288 1879 223582 11557 53
    (by decide) prime_288 lower_288_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 288 by decide)) upper_30_119)

theorem lower_290_223582 : Lower (oddPrimorial 290) 223582 11451 :=
  lower_step 289 1889 223582 11504 53
    (by decide) prime_289 lower_289_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 289 by decide)) upper_30_119)

theorem lower_291_223582 : Lower (oddPrimorial 291) 223582 11399 :=
  lower_step 290 1901 223582 11451 52
    (by decide) prime_290 lower_290_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 290 by decide)) upper_30_118)

theorem lower_292_223582 : Lower (oddPrimorial 292) 223582 11347 :=
  lower_step 291 1907 223582 11399 52
    (by decide) prime_291 lower_291_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 291 by decide)) upper_30_118)

theorem lower_293_223582 : Lower (oddPrimorial 293) 223582 11295 :=
  lower_step 292 1913 223582 11347 52
    (by decide) prime_292 lower_292_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 292 by decide)) upper_30_117)

theorem lower_294_223582 : Lower (oddPrimorial 294) 223582 11243 :=
  lower_step 293 1931 223582 11295 52
    (by decide) prime_293 lower_293_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 293 by decide)) upper_30_116)

theorem lower_295_223582 : Lower (oddPrimorial 295) 223582 11191 :=
  lower_step 294 1933 223582 11243 52
    (by decide) prime_294 lower_294_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 294 by decide)) upper_30_116)

theorem lower_296_223582 : Lower (oddPrimorial 296) 223582 11140 :=
  lower_step 295 1949 223582 11191 51
    (by decide) prime_295 lower_295_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 295 by decide)) upper_30_115)

theorem lower_297_223582 : Lower (oddPrimorial 297) 223582 11089 :=
  lower_step 296 1951 223582 11140 51
    (by decide) prime_296 lower_296_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 296 by decide)) upper_30_115)

theorem lower_298_223582 : Lower (oddPrimorial 298) 223582 11038 :=
  lower_step 297 1973 223582 11089 51
    (by decide) prime_297 lower_297_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 297 by decide)) upper_30_114)

theorem lower_299_223582 : Lower (oddPrimorial 299) 223582 10988 :=
  lower_step 298 1979 223582 11038 50
    (by decide) prime_298 lower_298_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 298 by decide)) upper_30_113)

theorem lower_300_223582 : Lower (oddPrimorial 300) 223582 10938 :=
  lower_step 299 1987 223582 10988 50
    (by decide) prime_299 lower_299_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 299 by decide)) upper_30_113)

theorem lower_301_223582 : Lower (oddPrimorial 301) 223582 10888 :=
  lower_step 300 1993 223582 10938 50
    (by decide) prime_300 lower_300_223582 (upper_divisor_mono (oddPrimorial_dvd (show 30 ≤ 300 by decide)) upper_30_113)

theorem lower_302_223582 : Lower (oddPrimorial 302) 223582 10838 :=
  lower_step 301 1997 223582 10888 50
    (by decide) prime_301 lower_301_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 301 by decide)) upper_29_112)

theorem lower_303_223582 : Lower (oddPrimorial 303) 223582 10788 :=
  lower_step 302 1999 223582 10838 50
    (by decide) prime_302 lower_302_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 302 by decide)) upper_29_112)

theorem lower_304_223582 : Lower (oddPrimorial 304) 223582 10738 :=
  lower_step 303 2003 223582 10788 50
    (by decide) prime_303 lower_303_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 303 by decide)) upper_29_112)

theorem lower_305_223582 : Lower (oddPrimorial 305) 223582 10688 :=
  lower_step 304 2011 223582 10738 50
    (by decide) prime_304 lower_304_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 304 by decide)) upper_29_112)

theorem lower_306_223582 : Lower (oddPrimorial 306) 223582 10639 :=
  lower_step 305 2017 223582 10688 49
    (by decide) prime_305 lower_305_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 305 by decide)) upper_29_111)

theorem lower_307_223582 : Lower (oddPrimorial 307) 223582 10590 :=
  lower_step 306 2027 223582 10639 49
    (by decide) prime_306 lower_306_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 306 by decide)) upper_29_111)

theorem lower_308_223582 : Lower (oddPrimorial 308) 223582 10541 :=
  lower_step 307 2029 223582 10590 49
    (by decide) prime_307 lower_307_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 307 by decide)) upper_29_111)

theorem lower_309_223582 : Lower (oddPrimorial 309) 223582 10492 :=
  lower_step 308 2039 223582 10541 49
    (by decide) prime_308 lower_308_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 308 by decide)) upper_29_110)

theorem lower_310_223582 : Lower (oddPrimorial 310) 223582 10444 :=
  lower_step 309 2053 223582 10492 48
    (by decide) prime_309 lower_309_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 309 by decide)) upper_29_109)

theorem lower_311_223582 : Lower (oddPrimorial 311) 223582 10396 :=
  lower_step 310 2063 223582 10444 48
    (by decide) prime_310 lower_310_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 310 by decide)) upper_29_109)

theorem lower_312_223582 : Lower (oddPrimorial 312) 223582 10348 :=
  lower_step 311 2069 223582 10396 48
    (by decide) prime_311 lower_311_223582 (upper_divisor_mono (oddPrimorial_dvd (show 29 ≤ 311 by decide)) upper_29_109)

theorem lower_313_223582 : Lower (oddPrimorial 313) 223582 10301 :=
  lower_step 312 2081 223582 10348 47
    (by decide) prime_312 lower_312_223582 (upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 312 by decide)) upper_28_108)

theorem lower_314_223582 : Lower (oddPrimorial 314) 223582 10254 :=
  lower_step 313 2083 223582 10301 47
    (by decide) prime_313 lower_313_223582 (upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 313 by decide)) upper_28_108)

theorem lower_315_223582 : Lower (oddPrimorial 315) 223582 10207 :=
  lower_step 314 2087 223582 10254 47
    (by decide) prime_314 lower_314_223582 (upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 314 by decide)) upper_28_108)

theorem lower_316_223582 : Lower (oddPrimorial 316) 223582 10160 :=
  lower_step 315 2089 223582 10207 47
    (by decide) prime_315 lower_315_223582 (upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 315 by decide)) upper_28_108)

theorem lower_317_223582 : Lower (oddPrimorial 317) 223582 10113 :=
  lower_step 316 2099 223582 10160 47
    (by decide) prime_316 lower_316_223582 (upper_divisor_mono (oddPrimorial_dvd (show 28 ≤ 316 by decide)) upper_28_107)

theorem lower_318_223582 : Lower (oddPrimorial 318) 223582 10067 :=
  lower_step 317 2111 223582 10113 46
    (by decide) prime_317 lower_317_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 317 by decide)) upper_27_106)

theorem lower_319_223582 : Lower (oddPrimorial 319) 223582 10021 :=
  lower_step 318 2113 223582 10067 46
    (by decide) prime_318 lower_318_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 318 by decide)) upper_27_106)

theorem lower_320_223582 : Lower (oddPrimorial 320) 223582 9975 :=
  lower_step 319 2129 223582 10021 46
    (by decide) prime_319 lower_319_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 319 by decide)) upper_27_106)

theorem lower_321_223582 : Lower (oddPrimorial 321) 223582 9930 :=
  lower_step 320 2131 223582 9975 45
    (by decide) prime_320 lower_320_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 320 by decide)) upper_27_105)

theorem lower_322_223582 : Lower (oddPrimorial 322) 223582 9885 :=
  lower_step 321 2137 223582 9930 45
    (by decide) prime_321 lower_321_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 321 by decide)) upper_27_105)

theorem lower_323_223582 : Lower (oddPrimorial 323) 223582 9840 :=
  lower_step 322 2141 223582 9885 45
    (by decide) prime_322 lower_322_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 322 by decide)) upper_27_105)

theorem lower_324_223582 : Lower (oddPrimorial 324) 223582 9795 :=
  lower_step 323 2143 223582 9840 45
    (by decide) prime_323 lower_323_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 323 by decide)) upper_27_105)

theorem lower_325_223582 : Lower (oddPrimorial 325) 223582 9750 :=
  lower_step 324 2153 223582 9795 45
    (by decide) prime_324 lower_324_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 324 by decide)) upper_27_104)

theorem lower_326_223582 : Lower (oddPrimorial 326) 223582 9705 :=
  lower_step 325 2161 223582 9750 45
    (by decide) prime_325 lower_325_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 325 by decide)) upper_27_104)

theorem lower_327_223582 : Lower (oddPrimorial 327) 223582 9660 :=
  lower_step 326 2179 223582 9705 45
    (by decide) prime_326 lower_326_223582 (upper_divisor_mono (oddPrimorial_dvd (show 27 ≤ 326 by decide)) upper_27_103)

theorem lower_328_223582 : Lower (oddPrimorial 328) 223582 9615 :=
  lower_step 327 2203 223582 9660 45
    (by decide) prime_327 lower_327_223582 (upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 327 by decide)) upper_26_102)

theorem lower_329_223582 : Lower (oddPrimorial 329) 223582 9570 :=
  lower_step 328 2207 223582 9615 45
    (by decide) prime_328 lower_328_223582 (upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 328 by decide)) upper_26_102)

theorem lower_330_223582 : Lower (oddPrimorial 330) 223582 9525 :=
  lower_step 329 2213 223582 9570 45
    (by decide) prime_329 lower_329_223582 (upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 329 by decide)) upper_26_102)

theorem lower_331_223582 : Lower (oddPrimorial 331) 223582 9480 :=
  lower_step 330 2221 223582 9525 45
    (by decide) prime_330 lower_330_223582 (upper_divisor_mono (oddPrimorial_dvd (show 26 ≤ 330 by decide)) upper_26_101)

theorem lower_332_223582 : Lower (oddPrimorial 332) 223582 9436 :=
  lower_step 331 2237 223582 9480 44
    (by decide) prime_331 lower_331_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 331 by decide)) upper_25_100)

theorem lower_333_223582 : Lower (oddPrimorial 333) 223582 9392 :=
  lower_step 332 2239 223582 9436 44
    (by decide) prime_332 lower_332_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 332 by decide)) upper_25_100)

theorem lower_334_223582 : Lower (oddPrimorial 334) 223582 9348 :=
  lower_step 333 2243 223582 9392 44
    (by decide) prime_333 lower_333_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 333 by decide)) upper_25_100)

theorem lower_335_223582 : Lower (oddPrimorial 335) 223582 9304 :=
  lower_step 334 2251 223582 9348 44
    (by decide) prime_334 lower_334_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 334 by decide)) upper_25_100)

theorem lower_336_223582 : Lower (oddPrimorial 336) 223582 9260 :=
  lower_step 335 2267 223582 9304 44
    (by decide) prime_335 lower_335_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 335 by decide)) upper_25_99)

theorem lower_337_223582 : Lower (oddPrimorial 337) 223582 9216 :=
  lower_step 336 2269 223582 9260 44
    (by decide) prime_336 lower_336_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 336 by decide)) upper_25_99)

theorem lower_338_223582 : Lower (oddPrimorial 338) 223582 9172 :=
  lower_step 337 2273 223582 9216 44
    (by decide) prime_337 lower_337_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 337 by decide)) upper_25_99)

theorem lower_339_223582 : Lower (oddPrimorial 339) 223582 9128 :=
  lower_step 338 2281 223582 9172 44
    (by decide) prime_338 lower_338_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 338 by decide)) upper_25_99)

theorem lower_340_223582 : Lower (oddPrimorial 340) 223582 9085 :=
  lower_step 339 2287 223582 9128 43
    (by decide) prime_339 lower_339_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 339 by decide)) upper_25_98)

theorem lower_341_223582 : Lower (oddPrimorial 341) 223582 9042 :=
  lower_step 340 2293 223582 9085 43
    (by decide) prime_340 lower_340_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 340 by decide)) upper_25_98)

theorem lower_342_223582 : Lower (oddPrimorial 342) 223582 8999 :=
  lower_step 341 2297 223582 9042 43
    (by decide) prime_341 lower_341_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 341 by decide)) upper_25_98)

theorem lower_343_223582 : Lower (oddPrimorial 343) 223582 8956 :=
  lower_step 342 2309 223582 8999 43
    (by decide) prime_342 lower_342_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 342 by decide)) upper_25_97)

theorem lower_344_223582 : Lower (oddPrimorial 344) 223582 8913 :=
  lower_step 343 2311 223582 8956 43
    (by decide) prime_343 lower_343_223582 (upper_divisor_mono (oddPrimorial_dvd (show 25 ≤ 343 by decide)) upper_25_97)

theorem lower_345_223582 : Lower (oddPrimorial 345) 223582 8870 :=
  lower_step 344 2333 223582 8913 43
    (by decide) prime_344 lower_344_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 344 by decide)) upper_24_96)

theorem lower_346_223582 : Lower (oddPrimorial 346) 223582 8827 :=
  lower_step 345 2339 223582 8870 43
    (by decide) prime_345 lower_345_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 345 by decide)) upper_24_96)

theorem lower_347_223582 : Lower (oddPrimorial 347) 223582 8784 :=
  lower_step 346 2341 223582 8827 43
    (by decide) prime_346 lower_346_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 346 by decide)) upper_24_96)

theorem lower_348_223582 : Lower (oddPrimorial 348) 223582 8741 :=
  lower_step 347 2347 223582 8784 43
    (by decide) prime_347 lower_347_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 347 by decide)) upper_24_96)

theorem lower_349_223582 : Lower (oddPrimorial 349) 223582 8698 :=
  lower_step 348 2351 223582 8741 43
    (by decide) prime_348 lower_348_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 348 by decide)) upper_24_96)

theorem lower_350_223582 : Lower (oddPrimorial 350) 223582 8655 :=
  lower_step 349 2357 223582 8698 43
    (by decide) prime_349 lower_349_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 349 by decide)) upper_24_95)

theorem lower_351_223582 : Lower (oddPrimorial 351) 223582 8612 :=
  lower_step 350 2371 223582 8655 43
    (by decide) prime_350 lower_350_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 350 by decide)) upper_24_95)

theorem lower_352_223582 : Lower (oddPrimorial 352) 223582 8569 :=
  lower_step 351 2377 223582 8612 43
    (by decide) prime_351 lower_351_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 351 by decide)) upper_24_95)

theorem lower_353_223582 : Lower (oddPrimorial 353) 223582 8527 :=
  lower_step 352 2381 223582 8569 42
    (by decide) prime_352 lower_352_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 352 by decide)) upper_24_94)

theorem lower_354_223582 : Lower (oddPrimorial 354) 223582 8485 :=
  lower_step 353 2383 223582 8527 42
    (by decide) prime_353 lower_353_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 353 by decide)) upper_24_94)

theorem lower_355_223582 : Lower (oddPrimorial 355) 223582 8443 :=
  lower_step 354 2389 223582 8485 42
    (by decide) prime_354 lower_354_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 354 by decide)) upper_24_94)

theorem lower_356_223582 : Lower (oddPrimorial 356) 223582 8401 :=
  lower_step 355 2393 223582 8443 42
    (by decide) prime_355 lower_355_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 355 by decide)) upper_24_94)

theorem lower_357_223582 : Lower (oddPrimorial 357) 223582 8359 :=
  lower_step 356 2399 223582 8401 42
    (by decide) prime_356 lower_356_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 356 by decide)) upper_24_94)

theorem lower_358_223582 : Lower (oddPrimorial 358) 223582 8318 :=
  lower_step 357 2411 223582 8359 41
    (by decide) prime_357 lower_357_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 357 by decide)) upper_24_93)

theorem lower_359_223582 : Lower (oddPrimorial 359) 223582 8277 :=
  lower_step 358 2417 223582 8318 41
    (by decide) prime_358 lower_358_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 358 by decide)) upper_24_93)

theorem lower_360_223582 : Lower (oddPrimorial 360) 223582 8236 :=
  lower_step 359 2423 223582 8277 41
    (by decide) prime_359 lower_359_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 359 by decide)) upper_24_93)

theorem lower_361_223582 : Lower (oddPrimorial 361) 223582 8195 :=
  lower_step 360 2437 223582 8236 41
    (by decide) prime_360 lower_360_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 360 by decide)) upper_24_92)

theorem lower_362_223582 : Lower (oddPrimorial 362) 223582 8154 :=
  lower_step 361 2441 223582 8195 41
    (by decide) prime_361 lower_361_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 361 by decide)) upper_24_92)

theorem lower_363_223582 : Lower (oddPrimorial 363) 223582 8113 :=
  lower_step 362 2447 223582 8154 41
    (by decide) prime_362 lower_362_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 362 by decide)) upper_24_92)

theorem lower_364_223582 : Lower (oddPrimorial 364) 223582 8073 :=
  lower_step 363 2459 223582 8113 40
    (by decide) prime_363 lower_363_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 363 by decide)) upper_24_91)

theorem lower_365_223582 : Lower (oddPrimorial 365) 223582 8033 :=
  lower_step 364 2467 223582 8073 40
    (by decide) prime_364 lower_364_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 364 by decide)) upper_24_91)

theorem lower_366_223582 : Lower (oddPrimorial 366) 223582 7993 :=
  lower_step 365 2473 223582 8033 40
    (by decide) prime_365 lower_365_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 365 by decide)) upper_24_91)

theorem lower_367_223582 : Lower (oddPrimorial 367) 223582 7953 :=
  lower_step 366 2477 223582 7993 40
    (by decide) prime_366 lower_366_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 366 by decide)) upper_24_91)

theorem lower_368_223582 : Lower (oddPrimorial 368) 223582 7913 :=
  lower_step 367 2503 223582 7953 40
    (by decide) prime_367 lower_367_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 367 by decide)) upper_24_90)

theorem lower_369_223582 : Lower (oddPrimorial 369) 223582 7873 :=
  lower_step 368 2521 223582 7913 40
    (by decide) prime_368 lower_368_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 368 by decide)) upper_24_89)

theorem lower_370_223582 : Lower (oddPrimorial 370) 223582 7833 :=
  lower_step 369 2531 223582 7873 40
    (by decide) prime_369 lower_369_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 369 by decide)) upper_24_89)

theorem lower_371_223582 : Lower (oddPrimorial 371) 223582 7793 :=
  lower_step 370 2539 223582 7833 40
    (by decide) prime_370 lower_370_223582 (upper_divisor_mono (oddPrimorial_dvd (show 24 ≤ 370 by decide)) upper_24_89)

theorem lower_372_223582 : Lower (oddPrimorial 372) 223582 7753 :=
  lower_step 371 2543 223582 7793 40
    (by decide) prime_371 lower_371_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 371 by decide)) upper_23_88)

theorem lower_373_223582 : Lower (oddPrimorial 373) 223582 7713 :=
  lower_step 372 2549 223582 7753 40
    (by decide) prime_372 lower_372_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 372 by decide)) upper_23_88)

theorem lower_374_223582 : Lower (oddPrimorial 374) 223582 7673 :=
  lower_step 373 2551 223582 7713 40
    (by decide) prime_373 lower_373_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 373 by decide)) upper_23_88)

theorem lower_375_223582 : Lower (oddPrimorial 375) 223582 7633 :=
  lower_step 374 2557 223582 7673 40
    (by decide) prime_374 lower_374_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 374 by decide)) upper_23_88)

theorem lower_376_223582 : Lower (oddPrimorial 376) 223582 7594 :=
  lower_step 375 2579 223582 7633 39
    (by decide) prime_375 lower_375_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 375 by decide)) upper_23_87)

theorem lower_377_223582 : Lower (oddPrimorial 377) 223582 7555 :=
  lower_step 376 2591 223582 7594 39
    (by decide) prime_376 lower_376_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 376 by decide)) upper_23_87)

theorem lower_378_223582 : Lower (oddPrimorial 378) 223582 7516 :=
  lower_step 377 2593 223582 7555 39
    (by decide) prime_377 lower_377_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 377 by decide)) upper_23_87)

theorem lower_379_223582 : Lower (oddPrimorial 379) 223582 7477 :=
  lower_step 378 2609 223582 7516 39
    (by decide) prime_378 lower_378_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 378 by decide)) upper_23_86)

theorem lower_380_223582 : Lower (oddPrimorial 380) 223582 7438 :=
  lower_step 379 2617 223582 7477 39
    (by decide) prime_379 lower_379_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 379 by decide)) upper_23_86)

theorem lower_381_223582 : Lower (oddPrimorial 381) 223582 7399 :=
  lower_step 380 2621 223582 7438 39
    (by decide) prime_380 lower_380_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 380 by decide)) upper_23_86)

theorem lower_382_223582 : Lower (oddPrimorial 382) 223582 7361 :=
  lower_step 381 2633 223582 7399 38
    (by decide) prime_381 lower_381_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 381 by decide)) upper_23_85)

theorem lower_383_223582 : Lower (oddPrimorial 383) 223582 7323 :=
  lower_step 382 2647 223582 7361 38
    (by decide) prime_382 lower_382_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 382 by decide)) upper_23_85)

theorem lower_384_223582 : Lower (oddPrimorial 384) 223582 7285 :=
  lower_step 383 2657 223582 7323 38
    (by decide) prime_383 lower_383_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 383 by decide)) upper_23_85)

theorem lower_385_223582 : Lower (oddPrimorial 385) 223582 7247 :=
  lower_step 384 2659 223582 7285 38
    (by decide) prime_384 lower_384_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 384 by decide)) upper_23_85)

theorem lower_386_223582 : Lower (oddPrimorial 386) 223582 7209 :=
  lower_step 385 2663 223582 7247 38
    (by decide) prime_385 lower_385_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 385 by decide)) upper_23_84)

theorem lower_387_223582 : Lower (oddPrimorial 387) 223582 7171 :=
  lower_step 386 2671 223582 7209 38
    (by decide) prime_386 lower_386_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 386 by decide)) upper_23_84)

theorem lower_388_223582 : Lower (oddPrimorial 388) 223582 7133 :=
  lower_step 387 2677 223582 7171 38
    (by decide) prime_387 lower_387_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 387 by decide)) upper_23_84)

theorem lower_389_223582 : Lower (oddPrimorial 389) 223582 7095 :=
  lower_step 388 2683 223582 7133 38
    (by decide) prime_388 lower_388_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 388 by decide)) upper_23_84)

theorem lower_390_223582 : Lower (oddPrimorial 390) 223582 7057 :=
  lower_step 389 2687 223582 7095 38
    (by decide) prime_389 lower_389_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 389 by decide)) upper_23_84)

theorem lower_391_223582 : Lower (oddPrimorial 391) 223582 7019 :=
  lower_step 390 2689 223582 7057 38
    (by decide) prime_390 lower_390_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 390 by decide)) upper_23_84)

theorem lower_392_223582 : Lower (oddPrimorial 392) 223582 6981 :=
  lower_step 391 2693 223582 7019 38
    (by decide) prime_391 lower_391_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 391 by decide)) upper_23_84)

theorem lower_393_223582 : Lower (oddPrimorial 393) 223582 6944 :=
  lower_step 392 2699 223582 6981 37
    (by decide) prime_392 lower_392_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 392 by decide)) upper_23_83)

theorem lower_394_223582 : Lower (oddPrimorial 394) 223582 6907 :=
  lower_step 393 2707 223582 6944 37
    (by decide) prime_393 lower_393_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 393 by decide)) upper_23_83)

theorem lower_395_223582 : Lower (oddPrimorial 395) 223582 6870 :=
  lower_step 394 2711 223582 6907 37
    (by decide) prime_394 lower_394_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 394 by decide)) upper_23_83)

theorem lower_396_223582 : Lower (oddPrimorial 396) 223582 6833 :=
  lower_step 395 2713 223582 6870 37
    (by decide) prime_395 lower_395_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 395 by decide)) upper_23_83)

theorem lower_397_223582 : Lower (oddPrimorial 397) 223582 6796 :=
  lower_step 396 2719 223582 6833 37
    (by decide) prime_396 lower_396_223582 (upper_divisor_mono (oddPrimorial_dvd (show 23 ≤ 396 by decide)) upper_23_83)

theorem lower_398_223582 : Lower (oddPrimorial 398) 223582 6759 :=
  lower_step 397 2729 223582 6796 37
    (by decide) prime_397 lower_397_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 397 by decide)) upper_22_82)

theorem lower_399_223582 : Lower (oddPrimorial 399) 223582 6722 :=
  lower_step 398 2731 223582 6759 37
    (by decide) prime_398 lower_398_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 398 by decide)) upper_22_82)

theorem lower_400_223582 : Lower (oddPrimorial 400) 223582 6685 :=
  lower_step 399 2741 223582 6722 37
    (by decide) prime_399 lower_399_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 399 by decide)) upper_22_82)

theorem lower_401_223582 : Lower (oddPrimorial 401) 223582 6648 :=
  lower_step 400 2749 223582 6685 37
    (by decide) prime_400 lower_400_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 400 by decide)) upper_22_82)

theorem lower_402_223582 : Lower (oddPrimorial 402) 223582 6611 :=
  lower_step 401 2753 223582 6648 37
    (by decide) prime_401 lower_401_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 401 by decide)) upper_22_82)

theorem lower_403_223582 : Lower (oddPrimorial 403) 223582 6574 :=
  lower_step 402 2767 223582 6611 37
    (by decide) prime_402 lower_402_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 402 by decide)) upper_22_81)

theorem lower_404_223582 : Lower (oddPrimorial 404) 223582 6537 :=
  lower_step 403 2777 223582 6574 37
    (by decide) prime_403 lower_403_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 403 by decide)) upper_22_81)

theorem lower_405_223582 : Lower (oddPrimorial 405) 223582 6500 :=
  lower_step 404 2789 223582 6537 37
    (by decide) prime_404 lower_404_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 404 by decide)) upper_22_81)

theorem lower_406_223582 : Lower (oddPrimorial 406) 223582 6463 :=
  lower_step 405 2791 223582 6500 37
    (by decide) prime_405 lower_405_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 405 by decide)) upper_22_81)

theorem lower_407_223582 : Lower (oddPrimorial 407) 223582 6427 :=
  lower_step 406 2797 223582 6463 36
    (by decide) prime_406 lower_406_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 406 by decide)) upper_22_80)

theorem lower_408_223582 : Lower (oddPrimorial 408) 223582 6391 :=
  lower_step 407 2801 223582 6427 36
    (by decide) prime_407 lower_407_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 407 by decide)) upper_22_80)

theorem lower_409_223582 : Lower (oddPrimorial 409) 223582 6355 :=
  lower_step 408 2803 223582 6391 36
    (by decide) prime_408 lower_408_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 408 by decide)) upper_22_80)

theorem lower_410_223582 : Lower (oddPrimorial 410) 223582 6319 :=
  lower_step 409 2819 223582 6355 36
    (by decide) prime_409 lower_409_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 409 by decide)) upper_22_80)

theorem lower_411_223582 : Lower (oddPrimorial 411) 223582 6283 :=
  lower_step 410 2833 223582 6319 36
    (by decide) prime_410 lower_410_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 410 by decide)) upper_22_79)

theorem lower_412_223582 : Lower (oddPrimorial 412) 223582 6247 :=
  lower_step 411 2837 223582 6283 36
    (by decide) prime_411 lower_411_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 411 by decide)) upper_22_79)

theorem lower_413_223582 : Lower (oddPrimorial 413) 223582 6211 :=
  lower_step 412 2843 223582 6247 36
    (by decide) prime_412 lower_412_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 412 by decide)) upper_22_79)

theorem lower_414_223582 : Lower (oddPrimorial 414) 223582 6175 :=
  lower_step 413 2851 223582 6211 36
    (by decide) prime_413 lower_413_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 413 by decide)) upper_22_79)

theorem lower_415_223582 : Lower (oddPrimorial 415) 223582 6139 :=
  lower_step 414 2857 223582 6175 36
    (by decide) prime_414 lower_414_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 414 by decide)) upper_22_79)

theorem lower_416_223582 : Lower (oddPrimorial 416) 223582 6103 :=
  lower_step 415 2861 223582 6139 36
    (by decide) prime_415 lower_415_223582 (upper_divisor_mono (oddPrimorial_dvd (show 22 ≤ 415 by decide)) upper_22_79)

theorem lower_417_223582 : Lower (oddPrimorial 417) 223582 6068 :=
  lower_step 416 2879 223582 6103 35
    (by decide) prime_416 lower_416_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 416 by decide)) upper_21_78)

theorem lower_418_223582 : Lower (oddPrimorial 418) 223582 6033 :=
  lower_step 417 2887 223582 6068 35
    (by decide) prime_417 lower_417_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 417 by decide)) upper_21_78)

theorem lower_419_223582 : Lower (oddPrimorial 419) 223582 5998 :=
  lower_step 418 2897 223582 6033 35
    (by decide) prime_418 lower_418_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 418 by decide)) upper_21_78)

theorem lower_420_223582 : Lower (oddPrimorial 420) 223582 5963 :=
  lower_step 419 2903 223582 5998 35
    (by decide) prime_419 lower_419_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 419 by decide)) upper_21_78)

theorem lower_421_223582 : Lower (oddPrimorial 421) 223582 5928 :=
  lower_step 420 2909 223582 5963 35
    (by decide) prime_420 lower_420_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 420 by decide)) upper_21_77)

theorem lower_422_223582 : Lower (oddPrimorial 422) 223582 5893 :=
  lower_step 421 2917 223582 5928 35
    (by decide) prime_421 lower_421_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 421 by decide)) upper_21_77)

theorem lower_423_223582 : Lower (oddPrimorial 423) 223582 5858 :=
  lower_step 422 2927 223582 5893 35
    (by decide) prime_422 lower_422_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 422 by decide)) upper_21_77)

theorem lower_424_223582 : Lower (oddPrimorial 424) 223582 5823 :=
  lower_step 423 2939 223582 5858 35
    (by decide) prime_423 lower_423_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 423 by decide)) upper_21_77)

theorem lower_425_223582 : Lower (oddPrimorial 425) 223582 5788 :=
  lower_step 424 2953 223582 5823 35
    (by decide) prime_424 lower_424_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 424 by decide)) upper_21_76)

theorem lower_426_223582 : Lower (oddPrimorial 426) 223582 5753 :=
  lower_step 425 2957 223582 5788 35
    (by decide) prime_425 lower_425_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 425 by decide)) upper_21_76)

theorem lower_427_223582 : Lower (oddPrimorial 427) 223582 5718 :=
  lower_step 426 2963 223582 5753 35
    (by decide) prime_426 lower_426_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 426 by decide)) upper_21_76)

theorem lower_428_223582 : Lower (oddPrimorial 428) 223582 5683 :=
  lower_step 427 2969 223582 5718 35
    (by decide) prime_427 lower_427_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 427 by decide)) upper_21_76)

theorem lower_429_223582 : Lower (oddPrimorial 429) 223582 5648 :=
  lower_step 428 2971 223582 5683 35
    (by decide) prime_428 lower_428_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 428 by decide)) upper_21_76)

theorem lower_430_223582 : Lower (oddPrimorial 430) 223582 5613 :=
  lower_step 429 2999 223582 5648 35
    (by decide) prime_429 lower_429_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 429 by decide)) upper_21_75)

theorem lower_431_223582 : Lower (oddPrimorial 431) 223582 5578 :=
  lower_step 430 3001 223582 5613 35
    (by decide) prime_430 lower_430_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 430 by decide)) upper_21_75)

theorem lower_432_223582 : Lower (oddPrimorial 432) 223582 5543 :=
  lower_step 431 3011 223582 5578 35
    (by decide) prime_431 lower_431_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 431 by decide)) upper_21_75)

theorem lower_433_223582 : Lower (oddPrimorial 433) 223582 5508 :=
  lower_step 432 3019 223582 5543 35
    (by decide) prime_432 lower_432_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 432 by decide)) upper_21_75)

theorem lower_434_223582 : Lower (oddPrimorial 434) 223582 5473 :=
  lower_step 433 3023 223582 5508 35
    (by decide) prime_433 lower_433_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 433 by decide)) upper_21_74)

theorem lower_435_223582 : Lower (oddPrimorial 435) 223582 5438 :=
  lower_step 434 3037 223582 5473 35
    (by decide) prime_434 lower_434_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 434 by decide)) upper_21_74)

theorem lower_436_223582 : Lower (oddPrimorial 436) 223582 5403 :=
  lower_step 435 3041 223582 5438 35
    (by decide) prime_435 lower_435_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 435 by decide)) upper_21_74)

theorem lower_437_223582 : Lower (oddPrimorial 437) 223582 5368 :=
  lower_step 436 3049 223582 5403 35
    (by decide) prime_436 lower_436_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 436 by decide)) upper_21_74)

theorem lower_438_223582 : Lower (oddPrimorial 438) 223582 5333 :=
  lower_step 437 3061 223582 5368 35
    (by decide) prime_437 lower_437_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 437 by decide)) upper_21_74)

theorem lower_439_223582 : Lower (oddPrimorial 439) 223582 5299 :=
  lower_step 438 3067 223582 5333 34
    (by decide) prime_438 lower_438_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 438 by decide)) upper_21_73)

theorem lower_440_223582 : Lower (oddPrimorial 440) 223582 5265 :=
  lower_step 439 3079 223582 5299 34
    (by decide) prime_439 lower_439_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 439 by decide)) upper_21_73)

theorem lower_441_223582 : Lower (oddPrimorial 441) 223582 5231 :=
  lower_step 440 3083 223582 5265 34
    (by decide) prime_440 lower_440_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 440 by decide)) upper_21_73)

theorem lower_442_223582 : Lower (oddPrimorial 442) 223582 5197 :=
  lower_step 441 3089 223582 5231 34
    (by decide) prime_441 lower_441_223582 (upper_divisor_mono (oddPrimorial_dvd (show 21 ≤ 441 by decide)) upper_21_73)

theorem lower_443_223582 : Lower (oddPrimorial 443) 223582 5164 :=
  lower_step 442 3109 223582 5197 33
    (by decide) prime_442 lower_442_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 442 by decide)) upper_20_72)

theorem lower_444_223582 : Lower (oddPrimorial 444) 223582 5131 :=
  lower_step 443 3119 223582 5164 33
    (by decide) prime_443 lower_443_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 443 by decide)) upper_20_72)

theorem lower_445_223582 : Lower (oddPrimorial 445) 223582 5098 :=
  lower_step 444 3121 223582 5131 33
    (by decide) prime_444 lower_444_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 444 by decide)) upper_20_72)

theorem lower_446_223582 : Lower (oddPrimorial 446) 223582 5065 :=
  lower_step 445 3137 223582 5098 33
    (by decide) prime_445 lower_445_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 445 by decide)) upper_20_72)

theorem lower_447_223582 : Lower (oddPrimorial 447) 223582 5032 :=
  lower_step 446 3163 223582 5065 33
    (by decide) prime_446 lower_446_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 446 by decide)) upper_20_71)

theorem lower_448_223582 : Lower (oddPrimorial 448) 223582 4999 :=
  lower_step 447 3167 223582 5032 33
    (by decide) prime_447 lower_447_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 447 by decide)) upper_20_71)

theorem lower_449_223582 : Lower (oddPrimorial 449) 223582 4966 :=
  lower_step 448 3169 223582 4999 33
    (by decide) prime_448 lower_448_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 448 by decide)) upper_20_71)

theorem lower_450_223582 : Lower (oddPrimorial 450) 223582 4933 :=
  lower_step 449 3181 223582 4966 33
    (by decide) prime_449 lower_449_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 449 by decide)) upper_20_71)

theorem lower_451_223582 : Lower (oddPrimorial 451) 223582 4900 :=
  lower_step 450 3187 223582 4933 33
    (by decide) prime_450 lower_450_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 450 by decide)) upper_20_71)

theorem lower_452_223582 : Lower (oddPrimorial 452) 223582 4867 :=
  lower_step 451 3191 223582 4900 33
    (by decide) prime_451 lower_451_223582 (upper_divisor_mono (oddPrimorial_dvd (show 20 ≤ 451 by decide)) upper_20_71)

theorem lower_453_223582 : Lower (oddPrimorial 453) 223582 4835 :=
  lower_step 452 3203 223582 4867 32
    (by decide) prime_452 lower_452_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 452 by decide)) upper_19_70)

theorem lower_454_223582 : Lower (oddPrimorial 454) 223582 4803 :=
  lower_step 453 3209 223582 4835 32
    (by decide) prime_453 lower_453_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 453 by decide)) upper_19_70)

theorem lower_455_223582 : Lower (oddPrimorial 455) 223582 4771 :=
  lower_step 454 3217 223582 4803 32
    (by decide) prime_454 lower_454_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 454 by decide)) upper_19_70)

theorem lower_456_223582 : Lower (oddPrimorial 456) 223582 4739 :=
  lower_step 455 3221 223582 4771 32
    (by decide) prime_455 lower_455_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 455 by decide)) upper_19_70)

theorem lower_457_223582 : Lower (oddPrimorial 457) 223582 4707 :=
  lower_step 456 3229 223582 4739 32
    (by decide) prime_456 lower_456_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 456 by decide)) upper_19_70)

theorem lower_458_223582 : Lower (oddPrimorial 458) 223582 4675 :=
  lower_step 457 3251 223582 4707 32
    (by decide) prime_457 lower_457_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 457 by decide)) upper_19_69)

theorem lower_459_223582 : Lower (oddPrimorial 459) 223582 4643 :=
  lower_step 458 3253 223582 4675 32
    (by decide) prime_458 lower_458_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 458 by decide)) upper_19_69)

theorem lower_460_223582 : Lower (oddPrimorial 460) 223582 4611 :=
  lower_step 459 3257 223582 4643 32
    (by decide) prime_459 lower_459_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 459 by decide)) upper_19_69)

theorem lower_461_223582 : Lower (oddPrimorial 461) 223582 4579 :=
  lower_step 460 3259 223582 4611 32
    (by decide) prime_460 lower_460_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 460 by decide)) upper_19_69)

theorem lower_462_223582 : Lower (oddPrimorial 462) 223582 4547 :=
  lower_step 461 3271 223582 4579 32
    (by decide) prime_461 lower_461_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 461 by decide)) upper_19_69)

theorem lower_463_223582 : Lower (oddPrimorial 463) 223582 4515 :=
  lower_step 462 3299 223582 4547 32
    (by decide) prime_462 lower_462_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 462 by decide)) upper_19_68)

theorem lower_464_223582 : Lower (oddPrimorial 464) 223582 4483 :=
  lower_step 463 3301 223582 4515 32
    (by decide) prime_463 lower_463_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 463 by decide)) upper_19_68)

theorem lower_465_223582 : Lower (oddPrimorial 465) 223582 4451 :=
  lower_step 464 3307 223582 4483 32
    (by decide) prime_464 lower_464_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 464 by decide)) upper_19_68)

theorem lower_466_223582 : Lower (oddPrimorial 466) 223582 4419 :=
  lower_step 465 3313 223582 4451 32
    (by decide) prime_465 lower_465_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 465 by decide)) upper_19_68)

theorem lower_467_223582 : Lower (oddPrimorial 467) 223582 4387 :=
  lower_step 466 3319 223582 4419 32
    (by decide) prime_466 lower_466_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 466 by decide)) upper_19_68)

theorem lower_468_223582 : Lower (oddPrimorial 468) 223582 4355 :=
  lower_step 467 3323 223582 4387 32
    (by decide) prime_467 lower_467_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 467 by decide)) upper_19_68)

theorem lower_469_223582 : Lower (oddPrimorial 469) 223582 4323 :=
  lower_step 468 3329 223582 4355 32
    (by decide) prime_468 lower_468_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 468 by decide)) upper_19_68)

theorem lower_470_223582 : Lower (oddPrimorial 470) 223582 4291 :=
  lower_step 469 3331 223582 4323 32
    (by decide) prime_469 lower_469_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 469 by decide)) upper_19_68)

theorem lower_471_223582 : Lower (oddPrimorial 471) 223582 4260 :=
  lower_step 470 3343 223582 4291 31
    (by decide) prime_470 lower_470_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 470 by decide)) upper_19_67)

theorem lower_472_223582 : Lower (oddPrimorial 472) 223582 4229 :=
  lower_step 471 3347 223582 4260 31
    (by decide) prime_471 lower_471_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 471 by decide)) upper_19_67)

theorem lower_473_223582 : Lower (oddPrimorial 473) 223582 4198 :=
  lower_step 472 3359 223582 4229 31
    (by decide) prime_472 lower_472_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 472 by decide)) upper_19_67)

theorem lower_474_223582 : Lower (oddPrimorial 474) 223582 4167 :=
  lower_step 473 3361 223582 4198 31
    (by decide) prime_473 lower_473_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 473 by decide)) upper_19_67)

theorem lower_475_223582 : Lower (oddPrimorial 475) 223582 4136 :=
  lower_step 474 3371 223582 4167 31
    (by decide) prime_474 lower_474_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 474 by decide)) upper_19_67)

theorem lower_476_223582 : Lower (oddPrimorial 476) 223582 4105 :=
  lower_step 475 3373 223582 4136 31
    (by decide) prime_475 lower_475_223582 (upper_divisor_mono (oddPrimorial_dvd (show 19 ≤ 475 by decide)) upper_19_67)

theorem lower_477_223582 : Lower (oddPrimorial 477) 223582 4074 :=
  lower_step 476 3389 223582 4105 31
    (by decide) prime_476 lower_476_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 476 by decide)) upper_18_66)

theorem lower_478_223582 : Lower (oddPrimorial 478) 223582 4043 :=
  lower_step 477 3391 223582 4074 31
    (by decide) prime_477 lower_477_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 477 by decide)) upper_18_66)

theorem lower_479_223582 : Lower (oddPrimorial 479) 223582 4012 :=
  lower_step 478 3407 223582 4043 31
    (by decide) prime_478 lower_478_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 478 by decide)) upper_18_66)

theorem lower_480_223582 : Lower (oddPrimorial 480) 223582 3981 :=
  lower_step 479 3413 223582 4012 31
    (by decide) prime_479 lower_479_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 479 by decide)) upper_18_66)

theorem lower_481_223582 : Lower (oddPrimorial 481) 223582 3950 :=
  lower_step 480 3433 223582 3981 31
    (by decide) prime_480 lower_480_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 480 by decide)) upper_18_66)

theorem lower_482_223582 : Lower (oddPrimorial 482) 223582 3920 :=
  lower_step 481 3449 223582 3950 30
    (by decide) prime_481 lower_481_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 481 by decide)) upper_18_65)

theorem lower_483_223582 : Lower (oddPrimorial 483) 223582 3890 :=
  lower_step 482 3457 223582 3920 30
    (by decide) prime_482 lower_482_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 482 by decide)) upper_18_65)

theorem lower_484_223582 : Lower (oddPrimorial 484) 223582 3860 :=
  lower_step 483 3461 223582 3890 30
    (by decide) prime_483 lower_483_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 483 by decide)) upper_18_65)

theorem lower_485_223582 : Lower (oddPrimorial 485) 223582 3830 :=
  lower_step 484 3463 223582 3860 30
    (by decide) prime_484 lower_484_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 484 by decide)) upper_18_65)

theorem lower_486_223582 : Lower (oddPrimorial 486) 223582 3800 :=
  lower_step 485 3467 223582 3830 30
    (by decide) prime_485 lower_485_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 485 by decide)) upper_18_65)

theorem lower_487_223582 : Lower (oddPrimorial 487) 223582 3770 :=
  lower_step 486 3469 223582 3800 30
    (by decide) prime_486 lower_486_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 486 by decide)) upper_18_65)

theorem lower_488_223582 : Lower (oddPrimorial 488) 223582 3740 :=
  lower_step 487 3491 223582 3770 30
    (by decide) prime_487 lower_487_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 487 by decide)) upper_18_65)

theorem lower_489_223582 : Lower (oddPrimorial 489) 223582 3710 :=
  lower_step 488 3499 223582 3740 30
    (by decide) prime_488 lower_488_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 488 by decide)) upper_18_64)

theorem lower_490_223582 : Lower (oddPrimorial 490) 223582 3680 :=
  lower_step 489 3511 223582 3710 30
    (by decide) prime_489 lower_489_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 489 by decide)) upper_18_64)

theorem lower_491_223582 : Lower (oddPrimorial 491) 223582 3650 :=
  lower_step 490 3517 223582 3680 30
    (by decide) prime_490 lower_490_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 490 by decide)) upper_18_64)

theorem lower_492_223582 : Lower (oddPrimorial 492) 223582 3620 :=
  lower_step 491 3527 223582 3650 30
    (by decide) prime_491 lower_491_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 491 by decide)) upper_18_64)

theorem lower_493_223582 : Lower (oddPrimorial 493) 223582 3590 :=
  lower_step 492 3529 223582 3620 30
    (by decide) prime_492 lower_492_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 492 by decide)) upper_18_64)

theorem lower_494_223582 : Lower (oddPrimorial 494) 223582 3560 :=
  lower_step 493 3533 223582 3590 30
    (by decide) prime_493 lower_493_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 493 by decide)) upper_18_64)

theorem lower_495_223582 : Lower (oddPrimorial 495) 223582 3530 :=
  lower_step 494 3539 223582 3560 30
    (by decide) prime_494 lower_494_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 494 by decide)) upper_18_64)

theorem lower_496_223582 : Lower (oddPrimorial 496) 223582 3500 :=
  lower_step 495 3541 223582 3530 30
    (by decide) prime_495 lower_495_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 495 by decide)) upper_18_64)

theorem lower_497_223582 : Lower (oddPrimorial 497) 223582 3470 :=
  lower_step 496 3547 223582 3500 30
    (by decide) prime_496 lower_496_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 496 by decide)) upper_18_64)

theorem lower_498_223582 : Lower (oddPrimorial 498) 223582 3441 :=
  lower_step 497 3557 223582 3470 29
    (by decide) prime_497 lower_497_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 497 by decide)) upper_18_63)

theorem lower_499_223582 : Lower (oddPrimorial 499) 223582 3412 :=
  lower_step 498 3559 223582 3441 29
    (by decide) prime_498 lower_498_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 498 by decide)) upper_18_63)

theorem lower_500_223582 : Lower (oddPrimorial 500) 223582 3383 :=
  lower_step 499 3571 223582 3412 29
    (by decide) prime_499 lower_499_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 499 by decide)) upper_18_63)

theorem lower_501_223582 : Lower (oddPrimorial 501) 223582 3354 :=
  lower_step 500 3581 223582 3383 29
    (by decide) prime_500 lower_500_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 500 by decide)) upper_18_63)

theorem lower_502_223582 : Lower (oddPrimorial 502) 223582 3325 :=
  lower_step 501 3583 223582 3354 29
    (by decide) prime_501 lower_501_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 501 by decide)) upper_18_63)

theorem lower_503_223582 : Lower (oddPrimorial 503) 223582 3296 :=
  lower_step 502 3593 223582 3325 29
    (by decide) prime_502 lower_502_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 502 by decide)) upper_18_63)

theorem lower_504_223582 : Lower (oddPrimorial 504) 223582 3267 :=
  lower_step 503 3607 223582 3296 29
    (by decide) prime_503 lower_503_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 503 by decide)) upper_18_62)

theorem lower_505_223582 : Lower (oddPrimorial 505) 223582 3238 :=
  lower_step 504 3613 223582 3267 29
    (by decide) prime_504 lower_504_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 504 by decide)) upper_18_62)

theorem lower_506_223582 : Lower (oddPrimorial 506) 223582 3209 :=
  lower_step 505 3617 223582 3238 29
    (by decide) prime_505 lower_505_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 505 by decide)) upper_18_62)

theorem lower_507_223582 : Lower (oddPrimorial 507) 223582 3180 :=
  lower_step 506 3623 223582 3209 29
    (by decide) prime_506 lower_506_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 506 by decide)) upper_18_62)

theorem lower_508_223582 : Lower (oddPrimorial 508) 223582 3151 :=
  lower_step 507 3631 223582 3180 29
    (by decide) prime_507 lower_507_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 507 by decide)) upper_18_62)

theorem lower_509_223582 : Lower (oddPrimorial 509) 223582 3122 :=
  lower_step 508 3637 223582 3151 29
    (by decide) prime_508 lower_508_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 508 by decide)) upper_18_62)

theorem lower_510_223582 : Lower (oddPrimorial 510) 223582 3093 :=
  lower_step 509 3643 223582 3122 29
    (by decide) prime_509 lower_509_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 509 by decide)) upper_18_62)

theorem lower_511_223582 : Lower (oddPrimorial 511) 223582 3064 :=
  lower_step 510 3659 223582 3093 29
    (by decide) prime_510 lower_510_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 510 by decide)) upper_18_62)

theorem lower_512_223582 : Lower (oddPrimorial 512) 223582 3035 :=
  lower_step 511 3671 223582 3064 29
    (by decide) prime_511 lower_511_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 511 by decide)) upper_18_61)

theorem lower_513_223582 : Lower (oddPrimorial 513) 223582 3006 :=
  lower_step 512 3673 223582 3035 29
    (by decide) prime_512 lower_512_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 512 by decide)) upper_18_61)

theorem lower_514_223582 : Lower (oddPrimorial 514) 223582 2977 :=
  lower_step 513 3677 223582 3006 29
    (by decide) prime_513 lower_513_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 513 by decide)) upper_18_61)

theorem lower_515_223582 : Lower (oddPrimorial 515) 223582 2948 :=
  lower_step 514 3691 223582 2977 29
    (by decide) prime_514 lower_514_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 514 by decide)) upper_18_61)

theorem lower_516_223582 : Lower (oddPrimorial 516) 223582 2919 :=
  lower_step 515 3697 223582 2948 29
    (by decide) prime_515 lower_515_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 515 by decide)) upper_18_61)

theorem lower_517_223582 : Lower (oddPrimorial 517) 223582 2890 :=
  lower_step 516 3701 223582 2919 29
    (by decide) prime_516 lower_516_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 516 by decide)) upper_18_61)

theorem lower_518_223582 : Lower (oddPrimorial 518) 223582 2861 :=
  lower_step 517 3709 223582 2890 29
    (by decide) prime_517 lower_517_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 517 by decide)) upper_18_61)

theorem lower_519_223582 : Lower (oddPrimorial 519) 223582 2832 :=
  lower_step 518 3719 223582 2861 29
    (by decide) prime_518 lower_518_223582 (upper_divisor_mono (oddPrimorial_dvd (show 18 ≤ 518 by decide)) upper_18_61)

theorem lower_520_223582 : Lower (oddPrimorial 520) 223582 2804 :=
  lower_step 519 3727 223582 2832 28
    (by decide) prime_519 lower_519_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 519 by decide)) upper_17_60)

theorem lower_521_223582 : Lower (oddPrimorial 521) 223582 2776 :=
  lower_step 520 3733 223582 2804 28
    (by decide) prime_520 lower_520_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 520 by decide)) upper_17_60)

theorem lower_522_223582 : Lower (oddPrimorial 522) 223582 2748 :=
  lower_step 521 3739 223582 2776 28
    (by decide) prime_521 lower_521_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 521 by decide)) upper_17_60)

theorem lower_523_223582 : Lower (oddPrimorial 523) 223582 2720 :=
  lower_step 522 3761 223582 2748 28
    (by decide) prime_522 lower_522_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 522 by decide)) upper_17_60)

theorem lower_524_223582 : Lower (oddPrimorial 524) 223582 2692 :=
  lower_step 523 3767 223582 2720 28
    (by decide) prime_523 lower_523_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 523 by decide)) upper_17_60)

theorem lower_525_223582 : Lower (oddPrimorial 525) 223582 2664 :=
  lower_step 524 3769 223582 2692 28
    (by decide) prime_524 lower_524_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 524 by decide)) upper_17_60)

theorem lower_526_223582 : Lower (oddPrimorial 526) 223582 2636 :=
  lower_step 525 3779 223582 2664 28
    (by decide) prime_525 lower_525_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 525 by decide)) upper_17_60)

theorem lower_527_223582 : Lower (oddPrimorial 527) 223582 2608 :=
  lower_step 526 3793 223582 2636 28
    (by decide) prime_526 lower_526_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 526 by decide)) upper_17_59)

theorem lower_528_223582 : Lower (oddPrimorial 528) 223582 2580 :=
  lower_step 527 3797 223582 2608 28
    (by decide) prime_527 lower_527_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 527 by decide)) upper_17_59)

theorem lower_529_223582 : Lower (oddPrimorial 529) 223582 2552 :=
  lower_step 528 3803 223582 2580 28
    (by decide) prime_528 lower_528_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 528 by decide)) upper_17_59)

theorem lower_530_223582 : Lower (oddPrimorial 530) 223582 2524 :=
  lower_step 529 3821 223582 2552 28
    (by decide) prime_529 lower_529_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 529 by decide)) upper_17_59)

theorem lower_531_223582 : Lower (oddPrimorial 531) 223582 2496 :=
  lower_step 530 3823 223582 2524 28
    (by decide) prime_530 lower_530_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 530 by decide)) upper_17_59)

theorem lower_532_223582 : Lower (oddPrimorial 532) 223582 2468 :=
  lower_step 531 3833 223582 2496 28
    (by decide) prime_531 lower_531_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 531 by decide)) upper_17_59)

theorem lower_533_223582 : Lower (oddPrimorial 533) 223582 2440 :=
  lower_step 532 3847 223582 2468 28
    (by decide) prime_532 lower_532_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 532 by decide)) upper_17_59)

theorem lower_534_223582 : Lower (oddPrimorial 534) 223582 2412 :=
  lower_step 533 3851 223582 2440 28
    (by decide) prime_533 lower_533_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 533 by decide)) upper_17_59)

theorem lower_535_223582 : Lower (oddPrimorial 535) 223582 2384 :=
  lower_step 534 3853 223582 2412 28
    (by decide) prime_534 lower_534_223582 (upper_divisor_mono (oddPrimorial_dvd (show 17 ≤ 534 by decide)) upper_17_59)

theorem lower_536_223582 : Lower (oddPrimorial 536) 223582 2357 :=
  lower_step 535 3863 223582 2384 27
    (by decide) prime_535 lower_535_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 535 by decide)) upper_16_58)

theorem lower_537_223582 : Lower (oddPrimorial 537) 223582 2330 :=
  lower_step 536 3877 223582 2357 27
    (by decide) prime_536 lower_536_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 536 by decide)) upper_16_58)

theorem lower_538_223582 : Lower (oddPrimorial 538) 223582 2303 :=
  lower_step 537 3881 223582 2330 27
    (by decide) prime_537 lower_537_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 537 by decide)) upper_16_58)

theorem lower_539_223582 : Lower (oddPrimorial 539) 223582 2276 :=
  lower_step 538 3889 223582 2303 27
    (by decide) prime_538 lower_538_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 538 by decide)) upper_16_58)

theorem lower_540_223582 : Lower (oddPrimorial 540) 223582 2249 :=
  lower_step 539 3907 223582 2276 27
    (by decide) prime_539 lower_539_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 539 by decide)) upper_16_58)

theorem lower_541_223582 : Lower (oddPrimorial 541) 223582 2222 :=
  lower_step 540 3911 223582 2249 27
    (by decide) prime_540 lower_540_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 540 by decide)) upper_16_58)

theorem lower_542_223582 : Lower (oddPrimorial 542) 223582 2195 :=
  lower_step 541 3917 223582 2222 27
    (by decide) prime_541 lower_541_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 541 by decide)) upper_16_58)

theorem lower_543_223582 : Lower (oddPrimorial 543) 223582 2168 :=
  lower_step 542 3919 223582 2195 27
    (by decide) prime_542 lower_542_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 542 by decide)) upper_16_58)

theorem lower_544_223582 : Lower (oddPrimorial 544) 223582 2142 :=
  lower_step 543 3923 223582 2168 26
    (by decide) prime_543 lower_543_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 543 by decide)) upper_16_57)

theorem lower_545_223582 : Lower (oddPrimorial 545) 223582 2116 :=
  lower_step 544 3929 223582 2142 26
    (by decide) prime_544 lower_544_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 544 by decide)) upper_16_57)

theorem lower_546_223582 : Lower (oddPrimorial 546) 223582 2090 :=
  lower_step 545 3931 223582 2116 26
    (by decide) prime_545 lower_545_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 545 by decide)) upper_16_57)

theorem lower_547_223582 : Lower (oddPrimorial 547) 223582 2064 :=
  lower_step 546 3943 223582 2090 26
    (by decide) prime_546 lower_546_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 546 by decide)) upper_16_57)

theorem lower_548_223582 : Lower (oddPrimorial 548) 223582 2038 :=
  lower_step 547 3947 223582 2064 26
    (by decide) prime_547 lower_547_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 547 by decide)) upper_16_57)

theorem lower_549_223582 : Lower (oddPrimorial 549) 223582 2012 :=
  lower_step 548 3967 223582 2038 26
    (by decide) prime_548 lower_548_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 548 by decide)) upper_16_57)

theorem lower_550_223582 : Lower (oddPrimorial 550) 223582 1986 :=
  lower_step 549 3989 223582 2012 26
    (by decide) prime_549 lower_549_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 549 by decide)) upper_16_57)

theorem lower_551_223582 : Lower (oddPrimorial 551) 223582 1960 :=
  lower_step 550 4001 223582 1986 26
    (by decide) prime_550 lower_550_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 550 by decide)) upper_16_56)

theorem lower_552_223582 : Lower (oddPrimorial 552) 223582 1934 :=
  lower_step 551 4003 223582 1960 26
    (by decide) prime_551 lower_551_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 551 by decide)) upper_16_56)

theorem lower_553_223582 : Lower (oddPrimorial 553) 223582 1908 :=
  lower_step 552 4007 223582 1934 26
    (by decide) prime_552 lower_552_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 552 by decide)) upper_16_56)

theorem lower_554_223582 : Lower (oddPrimorial 554) 223582 1882 :=
  lower_step 553 4013 223582 1908 26
    (by decide) prime_553 lower_553_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 553 by decide)) upper_16_56)

theorem lower_555_223582 : Lower (oddPrimorial 555) 223582 1856 :=
  lower_step 554 4019 223582 1882 26
    (by decide) prime_554 lower_554_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 554 by decide)) upper_16_56)

theorem lower_556_223582 : Lower (oddPrimorial 556) 223582 1830 :=
  lower_step 555 4021 223582 1856 26
    (by decide) prime_555 lower_555_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 555 by decide)) upper_16_56)

theorem lower_557_223582 : Lower (oddPrimorial 557) 223582 1804 :=
  lower_step 556 4027 223582 1830 26
    (by decide) prime_556 lower_556_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 556 by decide)) upper_16_56)

theorem lower_558_223582 : Lower (oddPrimorial 558) 223582 1778 :=
  lower_step 557 4049 223582 1804 26
    (by decide) prime_557 lower_557_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 557 by decide)) upper_16_56)

theorem lower_559_223582 : Lower (oddPrimorial 559) 223582 1752 :=
  lower_step 558 4051 223582 1778 26
    (by decide) prime_558 lower_558_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 558 by decide)) upper_16_56)

theorem lower_560_223582 : Lower (oddPrimorial 560) 223582 1726 :=
  lower_step 559 4057 223582 1752 26
    (by decide) prime_559 lower_559_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 559 by decide)) upper_16_56)

theorem lower_561_223582 : Lower (oddPrimorial 561) 223582 1700 :=
  lower_step 560 4073 223582 1726 26
    (by decide) prime_560 lower_560_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 560 by decide)) upper_16_55)

theorem lower_562_223582 : Lower (oddPrimorial 562) 223582 1674 :=
  lower_step 561 4079 223582 1700 26
    (by decide) prime_561 lower_561_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 561 by decide)) upper_16_55)

theorem lower_563_223582 : Lower (oddPrimorial 563) 223582 1648 :=
  lower_step 562 4091 223582 1674 26
    (by decide) prime_562 lower_562_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 562 by decide)) upper_16_55)

theorem lower_564_223582 : Lower (oddPrimorial 564) 223582 1622 :=
  lower_step 563 4093 223582 1648 26
    (by decide) prime_563 lower_563_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 563 by decide)) upper_16_55)

theorem lower_565_223582 : Lower (oddPrimorial 565) 223582 1596 :=
  lower_step 564 4099 223582 1622 26
    (by decide) prime_564 lower_564_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 564 by decide)) upper_16_55)

theorem lower_566_223582 : Lower (oddPrimorial 566) 223582 1570 :=
  lower_step 565 4111 223582 1596 26
    (by decide) prime_565 lower_565_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 565 by decide)) upper_16_55)

theorem lower_567_223582 : Lower (oddPrimorial 567) 223582 1544 :=
  lower_step 566 4127 223582 1570 26
    (by decide) prime_566 lower_566_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 566 by decide)) upper_16_55)

theorem lower_568_223582 : Lower (oddPrimorial 568) 223582 1518 :=
  lower_step 567 4129 223582 1544 26
    (by decide) prime_567 lower_567_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 567 by decide)) upper_16_55)

theorem lower_569_223582 : Lower (oddPrimorial 569) 223582 1492 :=
  lower_step 568 4133 223582 1518 26
    (by decide) prime_568 lower_568_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 568 by decide)) upper_16_55)

theorem lower_570_223582 : Lower (oddPrimorial 570) 223582 1466 :=
  lower_step 569 4139 223582 1492 26
    (by decide) prime_569 lower_569_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 569 by decide)) upper_16_55)

theorem lower_571_223582 : Lower (oddPrimorial 571) 223582 1440 :=
  lower_step 570 4153 223582 1466 26
    (by decide) prime_570 lower_570_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 570 by decide)) upper_16_54)

theorem lower_572_223582 : Lower (oddPrimorial 572) 223582 1414 :=
  lower_step 571 4157 223582 1440 26
    (by decide) prime_571 lower_571_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 571 by decide)) upper_16_54)

theorem lower_573_223582 : Lower (oddPrimorial 573) 223582 1388 :=
  lower_step 572 4159 223582 1414 26
    (by decide) prime_572 lower_572_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 572 by decide)) upper_16_54)

theorem lower_574_223582 : Lower (oddPrimorial 574) 223582 1362 :=
  lower_step 573 4177 223582 1388 26
    (by decide) prime_573 lower_573_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 573 by decide)) upper_16_54)

theorem lower_575_223582 : Lower (oddPrimorial 575) 223582 1336 :=
  lower_step 574 4201 223582 1362 26
    (by decide) prime_574 lower_574_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 574 by decide)) upper_16_54)

theorem lower_576_223582 : Lower (oddPrimorial 576) 223582 1310 :=
  lower_step 575 4211 223582 1336 26
    (by decide) prime_575 lower_575_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 575 by decide)) upper_16_54)

theorem lower_577_223582 : Lower (oddPrimorial 577) 223582 1284 :=
  lower_step 576 4217 223582 1310 26
    (by decide) prime_576 lower_576_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 576 by decide)) upper_16_54)

theorem lower_578_223582 : Lower (oddPrimorial 578) 223582 1258 :=
  lower_step 577 4219 223582 1284 26
    (by decide) prime_577 lower_577_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 577 by decide)) upper_16_53)

theorem lower_579_223582 : Lower (oddPrimorial 579) 223582 1232 :=
  lower_step 578 4229 223582 1258 26
    (by decide) prime_578 lower_578_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 578 by decide)) upper_16_53)

theorem lower_580_223582 : Lower (oddPrimorial 580) 223582 1206 :=
  lower_step 579 4231 223582 1232 26
    (by decide) prime_579 lower_579_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 579 by decide)) upper_16_53)

theorem lower_581_223582 : Lower (oddPrimorial 581) 223582 1180 :=
  lower_step 580 4241 223582 1206 26
    (by decide) prime_580 lower_580_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 580 by decide)) upper_16_53)

theorem lower_582_223582 : Lower (oddPrimorial 582) 223582 1154 :=
  lower_step 581 4243 223582 1180 26
    (by decide) prime_581 lower_581_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 581 by decide)) upper_16_53)

theorem lower_583_223582 : Lower (oddPrimorial 583) 223582 1128 :=
  lower_step 582 4253 223582 1154 26
    (by decide) prime_582 lower_582_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 582 by decide)) upper_16_53)

theorem lower_584_223582 : Lower (oddPrimorial 584) 223582 1102 :=
  lower_step 583 4259 223582 1128 26
    (by decide) prime_583 lower_583_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 583 by decide)) upper_16_53)

theorem lower_585_223582 : Lower (oddPrimorial 585) 223582 1076 :=
  lower_step 584 4261 223582 1102 26
    (by decide) prime_584 lower_584_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 584 by decide)) upper_16_53)

theorem lower_586_223582 : Lower (oddPrimorial 586) 223582 1050 :=
  lower_step 585 4271 223582 1076 26
    (by decide) prime_585 lower_585_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 585 by decide)) upper_16_53)

theorem lower_587_223582 : Lower (oddPrimorial 587) 223582 1024 :=
  lower_step 586 4273 223582 1050 26
    (by decide) prime_586 lower_586_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 586 by decide)) upper_16_53)

theorem lower_588_223582 : Lower (oddPrimorial 588) 223582 998 :=
  lower_step 587 4283 223582 1024 26
    (by decide) prime_587 lower_587_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 587 by decide)) upper_16_53)

theorem lower_589_223582 : Lower (oddPrimorial 589) 223582 972 :=
  lower_step 588 4289 223582 998 26
    (by decide) prime_588 lower_588_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 588 by decide)) upper_16_53)

theorem lower_590_223582 : Lower (oddPrimorial 590) 223582 946 :=
  lower_step 589 4297 223582 972 26
    (by decide) prime_589 lower_589_223582 (upper_divisor_mono (oddPrimorial_dvd (show 16 ≤ 589 by decide)) upper_16_53)

theorem lower_591_223582 : Lower (oddPrimorial 591) 223582 920 :=
  lower_step 590 4327 223582 946 26
    (by decide) prime_590 lower_590_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 590 by decide)) upper_15_52)

theorem lower_592_223582 : Lower (oddPrimorial 592) 223582 894 :=
  lower_step 591 4337 223582 920 26
    (by decide) prime_591 lower_591_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 591 by decide)) upper_15_52)

theorem lower_593_223582 : Lower (oddPrimorial 593) 223582 868 :=
  lower_step 592 4339 223582 894 26
    (by decide) prime_592 lower_592_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 592 by decide)) upper_15_52)

theorem lower_594_223582 : Lower (oddPrimorial 594) 223582 842 :=
  lower_step 593 4349 223582 868 26
    (by decide) prime_593 lower_593_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 593 by decide)) upper_15_52)

theorem lower_595_223582 : Lower (oddPrimorial 595) 223582 816 :=
  lower_step 594 4357 223582 842 26
    (by decide) prime_594 lower_594_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 594 by decide)) upper_15_52)

theorem lower_596_223582 : Lower (oddPrimorial 596) 223582 790 :=
  lower_step 595 4363 223582 816 26
    (by decide) prime_595 lower_595_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 595 by decide)) upper_15_52)

theorem lower_597_223582 : Lower (oddPrimorial 597) 223582 764 :=
  lower_step 596 4373 223582 790 26
    (by decide) prime_596 lower_596_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 596 by decide)) upper_15_52)

theorem lower_598_223582 : Lower (oddPrimorial 598) 223582 739 :=
  lower_step 597 4391 223582 764 25
    (by decide) prime_597 lower_597_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 597 by decide)) upper_15_51)

theorem lower_599_223582 : Lower (oddPrimorial 599) 223582 714 :=
  lower_step 598 4397 223582 739 25
    (by decide) prime_598 lower_598_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 598 by decide)) upper_15_51)

theorem lower_600_223582 : Lower (oddPrimorial 600) 223582 689 :=
  lower_step 599 4409 223582 714 25
    (by decide) prime_599 lower_599_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 599 by decide)) upper_15_51)

theorem lower_601_223582 : Lower (oddPrimorial 601) 223582 664 :=
  lower_step 600 4421 223582 689 25
    (by decide) prime_600 lower_600_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 600 by decide)) upper_15_51)

theorem lower_602_223582 : Lower (oddPrimorial 602) 223582 639 :=
  lower_step 601 4423 223582 664 25
    (by decide) prime_601 lower_601_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 601 by decide)) upper_15_51)

theorem lower_603_223582 : Lower (oddPrimorial 603) 223582 614 :=
  lower_step 602 4441 223582 639 25
    (by decide) prime_602 lower_602_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 602 by decide)) upper_15_51)

theorem lower_604_223582 : Lower (oddPrimorial 604) 223582 589 :=
  lower_step 603 4447 223582 614 25
    (by decide) prime_603 lower_603_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 603 by decide)) upper_15_51)

theorem lower_605_223582 : Lower (oddPrimorial 605) 223582 564 :=
  lower_step 604 4451 223582 589 25
    (by decide) prime_604 lower_604_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 604 by decide)) upper_15_51)

theorem lower_606_223582 : Lower (oddPrimorial 606) 223582 539 :=
  lower_step 605 4457 223582 564 25
    (by decide) prime_605 lower_605_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 605 by decide)) upper_15_51)

theorem lower_607_223582 : Lower (oddPrimorial 607) 223582 514 :=
  lower_step 606 4463 223582 539 25
    (by decide) prime_606 lower_606_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 606 by decide)) upper_15_51)

theorem lower_608_223582 : Lower (oddPrimorial 608) 223582 489 :=
  lower_step 607 4481 223582 514 25
    (by decide) prime_607 lower_607_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 607 by decide)) upper_15_50)

theorem lower_609_223582 : Lower (oddPrimorial 609) 223582 464 :=
  lower_step 608 4483 223582 489 25
    (by decide) prime_608 lower_608_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 608 by decide)) upper_15_50)

theorem lower_610_223582 : Lower (oddPrimorial 610) 223582 439 :=
  lower_step 609 4493 223582 464 25
    (by decide) prime_609 lower_609_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 609 by decide)) upper_15_50)

theorem lower_611_223582 : Lower (oddPrimorial 611) 223582 414 :=
  lower_step 610 4507 223582 439 25
    (by decide) prime_610 lower_610_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 610 by decide)) upper_15_50)

theorem lower_612_223582 : Lower (oddPrimorial 612) 223582 389 :=
  lower_step 611 4513 223582 414 25
    (by decide) prime_611 lower_611_223582 (upper_divisor_mono (oddPrimorial_dvd (show 15 ≤ 611 by decide)) upper_15_50)

end JacobsthalH612
