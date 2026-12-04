import V8PrimeGapCertificates
namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def cells_0 : List (ℕ×ℕ) := [(4,7), (8,8), (9,15), (16,24), (25,26), (27,31), (32,48), (49,63), (64,80), (81,120), (121,124), (125,127), (128,168), (169,242), (243,255), (256,288), (289,342), (343,360), (361,511), (512,528), (529,624), (625,728), (729,840), (841,960), (961,1023), (1024,1330), (1331,1368), (1369,1680), (1681,1848), (1849,2047), (2048,2186), (2187,2196), (2197,2208), (2209,2400), (2401,2808), (2809,3124), (3125,3480), (3481,3720), (3721,4095), (4096,4488), (4489,4912), (4913,5040), (5041,5328), (5329,6240), (6241,6560), (6561,6858), (6859,6888), (6889,7920), (7921,8191), (8192,9408), (9409,10200), (10201,10608), (10609,11448), (11449,11880), (11881,12166), (12167,12768), (12769,14640), (14641,15624), (15625,16128), (16129,16383), (16384,16806), (16807,17160), (17161,18768), (18769,19320), (19321,19682), (19683,22200), (22201,22800), (22801,24388), (24389,24648), (24649,26568), (26569,27888), (27889,28560), (28561,29790), (29791,29928), (29929,32040), (32041,32760), (32761,32767), (32768,36480), (36481,37248), (37249,38808), (38809,39600), (39601,44520), (44521,49728), (49729,50652), (50653,51528), (51529,52440), (52441,54288), (54289,57120), (57121,58080), (58081,59048), (59049,63000), (63001,65535), (65536,66048), (66049,68920), (68921,69168), (69169,72360), (72361,73440), (73441,76728), (76729,78124), (78125,78960), (78961,79506), (79507,80088), (80089,83520), (83521,85848), (85849,94248), (94249,96720), (96721,97968), (97969,100488), (100489,103822), (103823,109560), (109561,113568), (113569,117648), (117649,120408), (120409,121800), (121801,124608), (124609,128880), (128881,130320), (130321,131071), (131072,134688), (134689,139128), (139129,143640), (143641,146688), (146689,148876), (148877,151320), (151321,157608), (157609,160800), (160801,161050), (161051,167280), (167281,175560), (175561,177146), (177147,177240), (177241,185760), (185761,187488), (187489,192720), (192721,196248), (196249,201600), (201601,205378), (205379,208848), (208849,212520), (212521,214368), (214369,218088), (218089,226980), (226981,229440), (229441,237168), (237169,241080), (241081,249000), (249001,253008), (253009,259080), (259081,262143), (262144,271440), (271441,273528), (273529,279840), (279841,292680), (292681,299208), (299209,300762), (300763,310248), (310249,316968), (316969,323760), (323761,326040), (326041,332928), (332929,344568), (344569,351648), (351649,357910), (357911,358800), (358801,361200), (361201,368448), (368449,371292), (371293,375768), (375769,380688), (380689,383160), (383161,389016)]
private theorem sq_0_0 : (upperAt logRows 7)^2<4*4*10^36 := by
  rw [←upperFast_eq (b:=7) validLogs (by decide)]
  decide +kernel
private theorem sq_0_1 : (upperAt logRows 8)^2<4*8*10^36 := by
  rw [←upperFast_eq (b:=8) validLogs (by decide)]
  decide +kernel
private theorem sq_0_2 : (upperAt logRows 15)^2<4*9*10^36 := by
  rw [←upperFast_eq (b:=15) validLogs (by decide)]
  decide +kernel
private theorem sq_0_3 : (upperAt logRows 24)^2<4*16*10^36 := by
  rw [←upperFast_eq (b:=24) validLogs (by decide)]
  decide +kernel
private theorem sq_0_4 : (upperAt logRows 26)^2<4*25*10^36 := by
  rw [←upperFast_eq (b:=26) validLogs (by decide)]
  decide +kernel
private theorem sq_0_5 : (upperAt logRows 31)^2<4*27*10^36 := by
  rw [←upperFast_eq (b:=31) validLogs (by decide)]
  decide +kernel
private theorem sq_0_6 : (upperAt logRows 48)^2<4*32*10^36 := by
  rw [←upperFast_eq (b:=48) validLogs (by decide)]
  decide +kernel
private theorem sq_0_7 : (upperAt logRows 63)^2<4*49*10^36 := by
  rw [←upperFast_eq (b:=63) validLogs (by decide)]
  decide +kernel
private theorem sq_0_8 : (upperAt logRows 80)^2<4*64*10^36 := by
  rw [←upperFast_eq (b:=80) validLogs (by decide)]
  decide +kernel
private theorem sq_0_9 : (upperAt logRows 120)^2<4*81*10^36 := by
  rw [←upperFast_eq (b:=120) validLogs (by decide)]
  decide +kernel
private theorem sq_0_10 : (upperAt logRows 124)^2<4*121*10^36 := by
  rw [←upperFast_eq (b:=124) validLogs (by decide)]
  decide +kernel
private theorem sq_0_11 : (upperAt logRows 127)^2<4*125*10^36 := by
  rw [←upperFast_eq (b:=127) validLogs (by decide)]
  decide +kernel
private theorem sq_0_12 : (upperAt logRows 168)^2<4*128*10^36 := by
  rw [←upperFast_eq (b:=168) validLogs (by decide)]
  decide +kernel
private theorem sq_0_13 : (upperAt logRows 242)^2<4*169*10^36 := by
  rw [←upperFast_eq (b:=242) validLogs (by decide)]
  decide +kernel
private theorem sq_0_14 : (upperAt logRows 255)^2<4*243*10^36 := by
  rw [←upperFast_eq (b:=255) validLogs (by decide)]
  decide +kernel
private theorem sq_0_15 : (upperAt logRows 288)^2<4*256*10^36 := by
  rw [←upperFast_eq (b:=288) validLogs (by decide)]
  decide +kernel
private theorem sq_0_16 : (upperAt logRows 342)^2<4*289*10^36 := by
  rw [←upperFast_eq (b:=342) validLogs (by decide)]
  decide +kernel
private theorem sq_0_17 : (upperAt logRows 360)^2<4*343*10^36 := by
  rw [←upperFast_eq (b:=360) validLogs (by decide)]
  decide +kernel
private theorem sq_0_18 : (upperAt logRows 511)^2<4*361*10^36 := by
  rw [←upperFast_eq (b:=511) validLogs (by decide)]
  decide +kernel
private theorem sq_0_19 : (upperAt logRows 528)^2<4*512*10^36 := by
  rw [←upperFast_eq (b:=528) validLogs (by decide)]
  decide +kernel
private theorem sq_0_20 : (upperAt logRows 624)^2<4*529*10^36 := by
  rw [←upperFast_eq (b:=624) validLogs (by decide)]
  decide +kernel
private theorem sq_0_21 : (upperAt logRows 728)^2<4*625*10^36 := by
  rw [←upperFast_eq (b:=728) validLogs (by decide)]
  decide +kernel
private theorem sq_0_22 : (upperAt logRows 840)^2<4*729*10^36 := by
  rw [←upperFast_eq (b:=840) validLogs (by decide)]
  decide +kernel
private theorem sq_0_23 : (upperAt logRows 960)^2<4*841*10^36 := by
  rw [←upperFast_eq (b:=960) validLogs (by decide)]
  decide +kernel
private theorem sq_0_24 : (upperAt logRows 1023)^2<4*961*10^36 := by
  rw [←upperFast_eq (b:=1023) validLogs (by decide)]
  decide +kernel
private theorem sq_0_25 : (upperAt logRows 1330)^2<4*1024*10^36 := by
  rw [←upperFast_eq (b:=1330) validLogs (by decide)]
  decide +kernel
private theorem sq_0_26 : (upperAt logRows 1368)^2<4*1331*10^36 := by
  rw [←upperFast_eq (b:=1368) validLogs (by decide)]
  decide +kernel
private theorem sq_0_27 : (upperAt logRows 1680)^2<4*1369*10^36 := by
  rw [←upperFast_eq (b:=1680) validLogs (by decide)]
  decide +kernel
private theorem sq_0_28 : (upperAt logRows 1848)^2<4*1681*10^36 := by
  rw [←upperFast_eq (b:=1848) validLogs (by decide)]
  decide +kernel
private theorem sq_0_29 : (upperAt logRows 2047)^2<4*1849*10^36 := by
  rw [←upperFast_eq (b:=2047) validLogs (by decide)]
  decide +kernel
private theorem sq_0_30 : (upperAt logRows 2186)^2<4*2048*10^36 := by
  rw [←upperFast_eq (b:=2186) validLogs (by decide)]
  decide +kernel
private theorem sq_0_31 : (upperAt logRows 2196)^2<4*2187*10^36 := by
  rw [←upperFast_eq (b:=2196) validLogs (by decide)]
  decide +kernel
private theorem sq_0_32 : (upperAt logRows 2208)^2<4*2197*10^36 := by
  rw [←upperFast_eq (b:=2208) validLogs (by decide)]
  decide +kernel
private theorem sq_0_33 : (upperAt logRows 2400)^2<4*2209*10^36 := by
  rw [←upperFast_eq (b:=2400) validLogs (by decide)]
  decide +kernel
private theorem sq_0_34 : (upperAt logRows 2808)^2<4*2401*10^36 := by
  rw [←upperFast_eq (b:=2808) validLogs (by decide)]
  decide +kernel
private theorem sq_0_35 : (upperAt logRows 3124)^2<4*2809*10^36 := by
  rw [←upperFast_eq (b:=3124) validLogs (by decide)]
  decide +kernel
private theorem sq_0_36 : (upperAt logRows 3480)^2<4*3125*10^36 := by
  rw [←upperFast_eq (b:=3480) validLogs (by decide)]
  decide +kernel
private theorem sq_0_37 : (upperAt logRows 3720)^2<4*3481*10^36 := by
  rw [←upperFast_eq (b:=3720) validLogs (by decide)]
  decide +kernel
private theorem sq_0_38 : (upperAt logRows 4095)^2<4*3721*10^36 := by
  rw [←upperFast_eq (b:=4095) validLogs (by decide)]
  decide +kernel
private theorem sq_0_39 : (upperAt logRows 4488)^2<4*4096*10^36 := by
  rw [←upperFast_eq (b:=4488) validLogs (by decide)]
  decide +kernel
private theorem sq_0_40 : (upperAt logRows 4912)^2<4*4489*10^36 := by
  rw [←upperFast_eq (b:=4912) validLogs (by decide)]
  decide +kernel
private theorem sq_0_41 : (upperAt logRows 5040)^2<4*4913*10^36 := by
  rw [←upperFast_eq (b:=5040) validLogs (by decide)]
  decide +kernel
private theorem sq_0_42 : (upperAt logRows 5328)^2<4*5041*10^36 := by
  rw [←upperFast_eq (b:=5328) validLogs (by decide)]
  decide +kernel
private theorem sq_0_43 : (upperAt logRows 6240)^2<4*5329*10^36 := by
  rw [←upperFast_eq (b:=6240) validLogs (by decide)]
  decide +kernel
private theorem sq_0_44 : (upperAt logRows 6560)^2<4*6241*10^36 := by
  rw [←upperFast_eq (b:=6560) validLogs (by decide)]
  decide +kernel
private theorem sq_0_45 : (upperAt logRows 6858)^2<4*6561*10^36 := by
  rw [←upperFast_eq (b:=6858) validLogs (by decide)]
  decide +kernel
private theorem sq_0_46 : (upperAt logRows 6888)^2<4*6859*10^36 := by
  rw [←upperFast_eq (b:=6888) validLogs (by decide)]
  decide +kernel
private theorem sq_0_47 : (upperAt logRows 7920)^2<4*6889*10^36 := by
  rw [←upperFast_eq (b:=7920) validLogs (by decide)]
  decide +kernel
private theorem sq_0_48 : (upperAt logRows 8191)^2<4*7921*10^36 := by
  rw [←upperFast_eq (b:=8191) validLogs (by decide)]
  decide +kernel
private theorem sq_0_49 : (upperAt logRows 9408)^2<4*8192*10^36 := by
  rw [←upperFast_eq (b:=9408) validLogs (by decide)]
  decide +kernel
private theorem sq_0_50 : (upperAt logRows 10200)^2<4*9409*10^36 := by
  rw [←upperFast_eq (b:=10200) validLogs (by decide)]
  decide +kernel
private theorem sq_0_51 : (upperAt logRows 10608)^2<4*10201*10^36 := by
  rw [←upperFast_eq (b:=10608) validLogs (by decide)]
  decide +kernel
private theorem sq_0_52 : (upperAt logRows 11448)^2<4*10609*10^36 := by
  rw [←upperFast_eq (b:=11448) validLogs (by decide)]
  decide +kernel
private theorem sq_0_53 : (upperAt logRows 11880)^2<4*11449*10^36 := by
  rw [←upperFast_eq (b:=11880) validLogs (by decide)]
  decide +kernel
private theorem sq_0_54 : (upperAt logRows 12166)^2<4*11881*10^36 := by
  rw [←upperFast_eq (b:=12166) validLogs (by decide)]
  decide +kernel
private theorem sq_0_55 : (upperAt logRows 12768)^2<4*12167*10^36 := by
  rw [←upperFast_eq (b:=12768) validLogs (by decide)]
  decide +kernel
private theorem sq_0_56 : (upperAt logRows 14640)^2<4*12769*10^36 := by
  rw [←upperFast_eq (b:=14640) validLogs (by decide)]
  decide +kernel
private theorem sq_0_57 : (upperAt logRows 15624)^2<4*14641*10^36 := by
  rw [←upperFast_eq (b:=15624) validLogs (by decide)]
  decide +kernel
private theorem sq_0_58 : (upperAt logRows 16128)^2<4*15625*10^36 := by
  rw [←upperFast_eq (b:=16128) validLogs (by decide)]
  decide +kernel
private theorem sq_0_59 : (upperAt logRows 16383)^2<4*16129*10^36 := by
  rw [←upperFast_eq (b:=16383) validLogs (by decide)]
  decide +kernel
private theorem sq_0_60 : (upperAt logRows 16806)^2<4*16384*10^36 := by
  rw [←upperFast_eq (b:=16806) validLogs (by decide)]
  decide +kernel
private theorem sq_0_61 : (upperAt logRows 17160)^2<4*16807*10^36 := by
  rw [←upperFast_eq (b:=17160) validLogs (by decide)]
  decide +kernel
private theorem sq_0_62 : (upperAt logRows 18768)^2<4*17161*10^36 := by
  rw [←upperFast_eq (b:=18768) validLogs (by decide)]
  decide +kernel
private theorem sq_0_63 : (upperAt logRows 19320)^2<4*18769*10^36 := by
  rw [←upperFast_eq (b:=19320) validLogs (by decide)]
  decide +kernel
private theorem sq_0_64 : (upperAt logRows 19682)^2<4*19321*10^36 := by
  rw [←upperFast_eq (b:=19682) validLogs (by decide)]
  decide +kernel
private theorem sq_0_65 : (upperAt logRows 22200)^2<4*19683*10^36 := by
  rw [←upperFast_eq (b:=22200) validLogs (by decide)]
  decide +kernel
private theorem sq_0_66 : (upperAt logRows 22800)^2<4*22201*10^36 := by
  rw [←upperFast_eq (b:=22800) validLogs (by decide)]
  decide +kernel
private theorem sq_0_67 : (upperAt logRows 24388)^2<4*22801*10^36 := by
  rw [←upperFast_eq (b:=24388) validLogs (by decide)]
  decide +kernel
private theorem sq_0_68 : (upperAt logRows 24648)^2<4*24389*10^36 := by
  rw [←upperFast_eq (b:=24648) validLogs (by decide)]
  decide +kernel
private theorem sq_0_69 : (upperAt logRows 26568)^2<4*24649*10^36 := by
  rw [←upperFast_eq (b:=26568) validLogs (by decide)]
  decide +kernel
private theorem sq_0_70 : (upperAt logRows 27888)^2<4*26569*10^36 := by
  rw [←upperFast_eq (b:=27888) validLogs (by decide)]
  decide +kernel
private theorem sq_0_71 : (upperAt logRows 28560)^2<4*27889*10^36 := by
  rw [←upperFast_eq (b:=28560) validLogs (by decide)]
  decide +kernel
private theorem sq_0_72 : (upperAt logRows 29790)^2<4*28561*10^36 := by
  rw [←upperFast_eq (b:=29790) validLogs (by decide)]
  decide +kernel
private theorem sq_0_73 : (upperAt logRows 29928)^2<4*29791*10^36 := by
  rw [←upperFast_eq (b:=29928) validLogs (by decide)]
  decide +kernel
private theorem sq_0_74 : (upperAt logRows 32040)^2<4*29929*10^36 := by
  rw [←upperFast_eq (b:=32040) validLogs (by decide)]
  decide +kernel
private theorem sq_0_75 : (upperAt logRows 32760)^2<4*32041*10^36 := by
  rw [←upperFast_eq (b:=32760) validLogs (by decide)]
  decide +kernel
private theorem sq_0_76 : (upperAt logRows 32767)^2<4*32761*10^36 := by
  rw [←upperFast_eq (b:=32767) validLogs (by decide)]
  decide +kernel
private theorem sq_0_77 : (upperAt logRows 36480)^2<4*32768*10^36 := by
  rw [←upperFast_eq (b:=36480) validLogs (by decide)]
  decide +kernel
private theorem sq_0_78 : (upperAt logRows 37248)^2<4*36481*10^36 := by
  rw [←upperFast_eq (b:=37248) validLogs (by decide)]
  decide +kernel
private theorem sq_0_79 : (upperAt logRows 38808)^2<4*37249*10^36 := by
  rw [←upperFast_eq (b:=38808) validLogs (by decide)]
  decide +kernel
private theorem sq_0_80 : (upperAt logRows 39600)^2<4*38809*10^36 := by
  rw [←upperFast_eq (b:=39600) validLogs (by decide)]
  decide +kernel
private theorem sq_0_81 : (upperAt logRows 44520)^2<4*39601*10^36 := by
  rw [←upperFast_eq (b:=44520) validLogs (by decide)]
  decide +kernel
private theorem sq_0_82 : (upperAt logRows 49728)^2<4*44521*10^36 := by
  rw [←upperFast_eq (b:=49728) validLogs (by decide)]
  decide +kernel
private theorem sq_0_83 : (upperAt logRows 50652)^2<4*49729*10^36 := by
  rw [←upperFast_eq (b:=50652) validLogs (by decide)]
  decide +kernel
private theorem sq_0_84 : (upperAt logRows 51528)^2<4*50653*10^36 := by
  rw [←upperFast_eq (b:=51528) validLogs (by decide)]
  decide +kernel
private theorem sq_0_85 : (upperAt logRows 52440)^2<4*51529*10^36 := by
  rw [←upperFast_eq (b:=52440) validLogs (by decide)]
  decide +kernel
private theorem sq_0_86 : (upperAt logRows 54288)^2<4*52441*10^36 := by
  rw [←upperFast_eq (b:=54288) validLogs (by decide)]
  decide +kernel
private theorem sq_0_87 : (upperAt logRows 57120)^2<4*54289*10^36 := by
  rw [←upperFast_eq (b:=57120) validLogs (by decide)]
  decide +kernel
private theorem sq_0_88 : (upperAt logRows 58080)^2<4*57121*10^36 := by
  rw [←upperFast_eq (b:=58080) validLogs (by decide)]
  decide +kernel
private theorem sq_0_89 : (upperAt logRows 59048)^2<4*58081*10^36 := by
  rw [←upperFast_eq (b:=59048) validLogs (by decide)]
  decide +kernel
private theorem sq_0_90 : (upperAt logRows 63000)^2<4*59049*10^36 := by
  rw [←upperFast_eq (b:=63000) validLogs (by decide)]
  decide +kernel
private theorem sq_0_91 : (upperAt logRows 65535)^2<4*63001*10^36 := by
  rw [←upperFast_eq (b:=65535) validLogs (by decide)]
  decide +kernel
private theorem sq_0_92 : (upperAt logRows 66048)^2<4*65536*10^36 := by
  rw [←upperFast_eq (b:=66048) validLogs (by decide)]
  decide +kernel
private theorem sq_0_93 : (upperAt logRows 68920)^2<4*66049*10^36 := by
  rw [←upperFast_eq (b:=68920) validLogs (by decide)]
  decide +kernel
private theorem sq_0_94 : (upperAt logRows 69168)^2<4*68921*10^36 := by
  rw [←upperFast_eq (b:=69168) validLogs (by decide)]
  decide +kernel
private theorem sq_0_95 : (upperAt logRows 72360)^2<4*69169*10^36 := by
  rw [←upperFast_eq (b:=72360) validLogs (by decide)]
  decide +kernel
private theorem sq_0_96 : (upperAt logRows 73440)^2<4*72361*10^36 := by
  rw [←upperFast_eq (b:=73440) validLogs (by decide)]
  decide +kernel
private theorem sq_0_97 : (upperAt logRows 76728)^2<4*73441*10^36 := by
  rw [←upperFast_eq (b:=76728) validLogs (by decide)]
  decide +kernel
private theorem sq_0_98 : (upperAt logRows 78124)^2<4*76729*10^36 := by
  rw [←upperFast_eq (b:=78124) validLogs (by decide)]
  decide +kernel
private theorem sq_0_99 : (upperAt logRows 78960)^2<4*78125*10^36 := by
  rw [←upperFast_eq (b:=78960) validLogs (by decide)]
  decide +kernel
private theorem sq_0_100 : (upperAt logRows 79506)^2<4*78961*10^36 := by
  rw [←upperFast_eq (b:=79506) validLogs (by decide)]
  decide +kernel
private theorem sq_0_101 : (upperAt logRows 80088)^2<4*79507*10^36 := by
  rw [←upperFast_eq (b:=80088) validLogs (by decide)]
  decide +kernel
private theorem sq_0_102 : (upperAt logRows 83520)^2<4*80089*10^36 := by
  rw [←upperFast_eq (b:=83520) validLogs (by decide)]
  decide +kernel
private theorem sq_0_103 : (upperAt logRows 85848)^2<4*83521*10^36 := by
  rw [←upperFast_eq (b:=85848) validLogs (by decide)]
  decide +kernel
private theorem sq_0_104 : (upperAt logRows 94248)^2<4*85849*10^36 := by
  rw [←upperFast_eq (b:=94248) validLogs (by decide)]
  decide +kernel
private theorem sq_0_105 : (upperAt logRows 96720)^2<4*94249*10^36 := by
  rw [←upperFast_eq (b:=96720) validLogs (by decide)]
  decide +kernel
private theorem sq_0_106 : (upperAt logRows 97968)^2<4*96721*10^36 := by
  rw [←upperFast_eq (b:=97968) validLogs (by decide)]
  decide +kernel
private theorem sq_0_107 : (upperAt logRows 100488)^2<4*97969*10^36 := by
  rw [←upperFast_eq (b:=100488) validLogs (by decide)]
  decide +kernel
private theorem sq_0_108 : (upperAt logRows 103822)^2<4*100489*10^36 := by
  rw [←upperFast_eq (b:=103822) validLogs (by decide)]
  decide +kernel
private theorem sq_0_109 : (upperAt logRows 109560)^2<4*103823*10^36 := by
  rw [←upperFast_eq (b:=109560) validLogs (by decide)]
  decide +kernel
private theorem sq_0_110 : (upperAt logRows 113568)^2<4*109561*10^36 := by
  rw [←upperFast_eq (b:=113568) validLogs (by decide)]
  decide +kernel
private theorem sq_0_111 : (upperAt logRows 117648)^2<4*113569*10^36 := by
  rw [←upperFast_eq (b:=117648) validLogs (by decide)]
  decide +kernel
private theorem sq_0_112 : (upperAt logRows 120408)^2<4*117649*10^36 := by
  rw [←upperFast_eq (b:=120408) validLogs (by decide)]
  decide +kernel
private theorem sq_0_113 : (upperAt logRows 121800)^2<4*120409*10^36 := by
  rw [←upperFast_eq (b:=121800) validLogs (by decide)]
  decide +kernel
private theorem sq_0_114 : (upperAt logRows 124608)^2<4*121801*10^36 := by
  rw [←upperFast_eq (b:=124608) validLogs (by decide)]
  decide +kernel
private theorem sq_0_115 : (upperAt logRows 128880)^2<4*124609*10^36 := by
  rw [←upperFast_eq (b:=128880) validLogs (by decide)]
  decide +kernel
private theorem sq_0_116 : (upperAt logRows 130320)^2<4*128881*10^36 := by
  rw [←upperFast_eq (b:=130320) validLogs (by decide)]
  decide +kernel
private theorem sq_0_117 : (upperAt logRows 131071)^2<4*130321*10^36 := by
  rw [←upperFast_eq (b:=131071) validLogs (by decide)]
  decide +kernel
private theorem sq_0_118 : (upperAt logRows 134688)^2<4*131072*10^36 := by
  rw [←upperFast_eq (b:=134688) validLogs (by decide)]
  decide +kernel
private theorem sq_0_119 : (upperAt logRows 139128)^2<4*134689*10^36 := by
  rw [←upperFast_eq (b:=139128) validLogs (by decide)]
  decide +kernel
private theorem sq_0_120 : (upperAt logRows 143640)^2<4*139129*10^36 := by
  rw [←upperFast_eq (b:=143640) validLogs (by decide)]
  decide +kernel
private theorem sq_0_121 : (upperAt logRows 146688)^2<4*143641*10^36 := by
  rw [←upperFast_eq (b:=146688) validLogs (by decide)]
  decide +kernel
private theorem sq_0_122 : (upperAt logRows 148876)^2<4*146689*10^36 := by
  rw [←upperFast_eq (b:=148876) validLogs (by decide)]
  decide +kernel
private theorem sq_0_123 : (upperAt logRows 151320)^2<4*148877*10^36 := by
  rw [←upperFast_eq (b:=151320) validLogs (by decide)]
  decide +kernel
private theorem sq_0_124 : (upperAt logRows 157608)^2<4*151321*10^36 := by
  rw [←upperFast_eq (b:=157608) validLogs (by decide)]
  decide +kernel
private theorem sq_0_125 : (upperAt logRows 160800)^2<4*157609*10^36 := by
  rw [←upperFast_eq (b:=160800) validLogs (by decide)]
  decide +kernel
private theorem sq_0_126 : (upperAt logRows 161050)^2<4*160801*10^36 := by
  rw [←upperFast_eq (b:=161050) validLogs (by decide)]
  decide +kernel
private theorem sq_0_127 : (upperAt logRows 167280)^2<4*161051*10^36 := by
  rw [←upperFast_eq (b:=167280) validLogs (by decide)]
  decide +kernel
private theorem sq_0_128 : (upperAt logRows 175560)^2<4*167281*10^36 := by
  rw [←upperFast_eq (b:=175560) validLogs (by decide)]
  decide +kernel
private theorem sq_0_129 : (upperAt logRows 177146)^2<4*175561*10^36 := by
  rw [←upperFast_eq (b:=177146) validLogs (by decide)]
  decide +kernel
private theorem sq_0_130 : (upperAt logRows 177240)^2<4*177147*10^36 := by
  rw [←upperFast_eq (b:=177240) validLogs (by decide)]
  decide +kernel
private theorem sq_0_131 : (upperAt logRows 185760)^2<4*177241*10^36 := by
  rw [←upperFast_eq (b:=185760) validLogs (by decide)]
  decide +kernel
private theorem sq_0_132 : (upperAt logRows 187488)^2<4*185761*10^36 := by
  rw [←upperFast_eq (b:=187488) validLogs (by decide)]
  decide +kernel
private theorem sq_0_133 : (upperAt logRows 192720)^2<4*187489*10^36 := by
  rw [←upperFast_eq (b:=192720) validLogs (by decide)]
  decide +kernel
private theorem sq_0_134 : (upperAt logRows 196248)^2<4*192721*10^36 := by
  rw [←upperFast_eq (b:=196248) validLogs (by decide)]
  decide +kernel
private theorem sq_0_135 : (upperAt logRows 201600)^2<4*196249*10^36 := by
  rw [←upperFast_eq (b:=201600) validLogs (by decide)]
  decide +kernel
private theorem sq_0_136 : (upperAt logRows 205378)^2<4*201601*10^36 := by
  rw [←upperFast_eq (b:=205378) validLogs (by decide)]
  decide +kernel
private theorem sq_0_137 : (upperAt logRows 208848)^2<4*205379*10^36 := by
  rw [←upperFast_eq (b:=208848) validLogs (by decide)]
  decide +kernel
private theorem sq_0_138 : (upperAt logRows 212520)^2<4*208849*10^36 := by
  rw [←upperFast_eq (b:=212520) validLogs (by decide)]
  decide +kernel
private theorem sq_0_139 : (upperAt logRows 214368)^2<4*212521*10^36 := by
  rw [←upperFast_eq (b:=214368) validLogs (by decide)]
  decide +kernel
private theorem sq_0_140 : (upperAt logRows 218088)^2<4*214369*10^36 := by
  rw [←upperFast_eq (b:=218088) validLogs (by decide)]
  decide +kernel
private theorem sq_0_141 : (upperAt logRows 226980)^2<4*218089*10^36 := by
  rw [←upperFast_eq (b:=226980) validLogs (by decide)]
  decide +kernel
private theorem sq_0_142 : (upperAt logRows 229440)^2<4*226981*10^36 := by
  rw [←upperFast_eq (b:=229440) validLogs (by decide)]
  decide +kernel
private theorem sq_0_143 : (upperAt logRows 237168)^2<4*229441*10^36 := by
  rw [←upperFast_eq (b:=237168) validLogs (by decide)]
  decide +kernel
private theorem sq_0_144 : (upperAt logRows 241080)^2<4*237169*10^36 := by
  rw [←upperFast_eq (b:=241080) validLogs (by decide)]
  decide +kernel
private theorem sq_0_145 : (upperAt logRows 249000)^2<4*241081*10^36 := by
  rw [←upperFast_eq (b:=249000) validLogs (by decide)]
  decide +kernel
private theorem sq_0_146 : (upperAt logRows 253008)^2<4*249001*10^36 := by
  rw [←upperFast_eq (b:=253008) validLogs (by decide)]
  decide +kernel
private theorem sq_0_147 : (upperAt logRows 259080)^2<4*253009*10^36 := by
  rw [←upperFast_eq (b:=259080) validLogs (by decide)]
  decide +kernel
private theorem sq_0_148 : (upperAt logRows 262143)^2<4*259081*10^36 := by
  rw [←upperFast_eq (b:=262143) validLogs (by decide)]
  decide +kernel
private theorem sq_0_149 : (upperAt logRows 271440)^2<4*262144*10^36 := by
  rw [←upperFast_eq (b:=271440) validLogs (by decide)]
  decide +kernel
private theorem sq_0_150 : (upperAt logRows 273528)^2<4*271441*10^36 := by
  rw [←upperFast_eq (b:=273528) validLogs (by decide)]
  decide +kernel
private theorem sq_0_151 : (upperAt logRows 279840)^2<4*273529*10^36 := by
  rw [←upperFast_eq (b:=279840) validLogs (by decide)]
  decide +kernel
private theorem sq_0_152 : (upperAt logRows 292680)^2<4*279841*10^36 := by
  rw [←upperFast_eq (b:=292680) validLogs (by decide)]
  decide +kernel
private theorem sq_0_153 : (upperAt logRows 299208)^2<4*292681*10^36 := by
  rw [←upperFast_eq (b:=299208) validLogs (by decide)]
  decide +kernel
private theorem sq_0_154 : (upperAt logRows 300762)^2<4*299209*10^36 := by
  rw [←upperFast_eq (b:=300762) validLogs (by decide)]
  decide +kernel
private theorem sq_0_155 : (upperAt logRows 310248)^2<4*300763*10^36 := by
  rw [←upperFast_eq (b:=310248) validLogs (by decide)]
  decide +kernel
private theorem sq_0_156 : (upperAt logRows 316968)^2<4*310249*10^36 := by
  rw [←upperFast_eq (b:=316968) validLogs (by decide)]
  decide +kernel
private theorem sq_0_157 : (upperAt logRows 323760)^2<4*316969*10^36 := by
  rw [←upperFast_eq (b:=323760) validLogs (by decide)]
  decide +kernel
private theorem sq_0_158 : (upperAt logRows 326040)^2<4*323761*10^36 := by
  rw [←upperFast_eq (b:=326040) validLogs (by decide)]
  decide +kernel
private theorem sq_0_159 : (upperAt logRows 332928)^2<4*326041*10^36 := by
  rw [←upperFast_eq (b:=332928) validLogs (by decide)]
  decide +kernel
private theorem sq_0_160 : (upperAt logRows 344568)^2<4*332929*10^36 := by
  rw [←upperFast_eq (b:=344568) validLogs (by decide)]
  decide +kernel
private theorem sq_0_161 : (upperAt logRows 351648)^2<4*344569*10^36 := by
  rw [←upperFast_eq (b:=351648) validLogs (by decide)]
  decide +kernel
private theorem sq_0_162 : (upperAt logRows 357910)^2<4*351649*10^36 := by
  rw [←upperFast_eq (b:=357910) validLogs (by decide)]
  decide +kernel
private theorem sq_0_163 : (upperAt logRows 358800)^2<4*357911*10^36 := by
  rw [←upperFast_eq (b:=358800) validLogs (by decide)]
  decide +kernel
private theorem sq_0_164 : (upperAt logRows 361200)^2<4*358801*10^36 := by
  rw [←upperFast_eq (b:=361200) validLogs (by decide)]
  decide +kernel
private theorem sq_0_165 : (upperAt logRows 368448)^2<4*361201*10^36 := by
  rw [←upperFast_eq (b:=368448) validLogs (by decide)]
  decide +kernel
private theorem sq_0_166 : (upperAt logRows 371292)^2<4*368449*10^36 := by
  rw [←upperFast_eq (b:=371292) validLogs (by decide)]
  decide +kernel
private theorem sq_0_167 : (upperAt logRows 375768)^2<4*371293*10^36 := by
  rw [←upperFast_eq (b:=375768) validLogs (by decide)]
  decide +kernel
private theorem sq_0_168 : (upperAt logRows 380688)^2<4*375769*10^36 := by
  rw [←upperFast_eq (b:=380688) validLogs (by decide)]
  decide +kernel
private theorem sq_0_169 : (upperAt logRows 383160)^2<4*380689*10^36 := by
  rw [←upperFast_eq (b:=383160) validLogs (by decide)]
  decide +kernel
private theorem sq_0_170 : (upperAt logRows 389016)^2<4*383161*10^36 := by
  rw [←upperFast_eq (b:=389016) validLogs (by decide)]
  decide +kernel
theorem checkedCells_0 : CellsValid logRows 4 cells_0 := by
  refine ⟨rfl,by decide,sq_0_0,?_⟩
  refine ⟨rfl,by decide,sq_0_1,?_⟩
  refine ⟨rfl,by decide,sq_0_2,?_⟩
  refine ⟨rfl,by decide,sq_0_3,?_⟩
  refine ⟨rfl,by decide,sq_0_4,?_⟩
  refine ⟨rfl,by decide,sq_0_5,?_⟩
  refine ⟨rfl,by decide,sq_0_6,?_⟩
  refine ⟨rfl,by decide,sq_0_7,?_⟩
  refine ⟨rfl,by decide,sq_0_8,?_⟩
  refine ⟨rfl,by decide,sq_0_9,?_⟩
  refine ⟨rfl,by decide,sq_0_10,?_⟩
  refine ⟨rfl,by decide,sq_0_11,?_⟩
  refine ⟨rfl,by decide,sq_0_12,?_⟩
  refine ⟨rfl,by decide,sq_0_13,?_⟩
  refine ⟨rfl,by decide,sq_0_14,?_⟩
  refine ⟨rfl,by decide,sq_0_15,?_⟩
  refine ⟨rfl,by decide,sq_0_16,?_⟩
  refine ⟨rfl,by decide,sq_0_17,?_⟩
  refine ⟨rfl,by decide,sq_0_18,?_⟩
  refine ⟨rfl,by decide,sq_0_19,?_⟩
  refine ⟨rfl,by decide,sq_0_20,?_⟩
  refine ⟨rfl,by decide,sq_0_21,?_⟩
  refine ⟨rfl,by decide,sq_0_22,?_⟩
  refine ⟨rfl,by decide,sq_0_23,?_⟩
  refine ⟨rfl,by decide,sq_0_24,?_⟩
  refine ⟨rfl,by decide,sq_0_25,?_⟩
  refine ⟨rfl,by decide,sq_0_26,?_⟩
  refine ⟨rfl,by decide,sq_0_27,?_⟩
  refine ⟨rfl,by decide,sq_0_28,?_⟩
  refine ⟨rfl,by decide,sq_0_29,?_⟩
  refine ⟨rfl,by decide,sq_0_30,?_⟩
  refine ⟨rfl,by decide,sq_0_31,?_⟩
  refine ⟨rfl,by decide,sq_0_32,?_⟩
  refine ⟨rfl,by decide,sq_0_33,?_⟩
  refine ⟨rfl,by decide,sq_0_34,?_⟩
  refine ⟨rfl,by decide,sq_0_35,?_⟩
  refine ⟨rfl,by decide,sq_0_36,?_⟩
  refine ⟨rfl,by decide,sq_0_37,?_⟩
  refine ⟨rfl,by decide,sq_0_38,?_⟩
  refine ⟨rfl,by decide,sq_0_39,?_⟩
  refine ⟨rfl,by decide,sq_0_40,?_⟩
  refine ⟨rfl,by decide,sq_0_41,?_⟩
  refine ⟨rfl,by decide,sq_0_42,?_⟩
  refine ⟨rfl,by decide,sq_0_43,?_⟩
  refine ⟨rfl,by decide,sq_0_44,?_⟩
  refine ⟨rfl,by decide,sq_0_45,?_⟩
  refine ⟨rfl,by decide,sq_0_46,?_⟩
  refine ⟨rfl,by decide,sq_0_47,?_⟩
  refine ⟨rfl,by decide,sq_0_48,?_⟩
  refine ⟨rfl,by decide,sq_0_49,?_⟩
  refine ⟨rfl,by decide,sq_0_50,?_⟩
  refine ⟨rfl,by decide,sq_0_51,?_⟩
  refine ⟨rfl,by decide,sq_0_52,?_⟩
  refine ⟨rfl,by decide,sq_0_53,?_⟩
  refine ⟨rfl,by decide,sq_0_54,?_⟩
  refine ⟨rfl,by decide,sq_0_55,?_⟩
  refine ⟨rfl,by decide,sq_0_56,?_⟩
  refine ⟨rfl,by decide,sq_0_57,?_⟩
  refine ⟨rfl,by decide,sq_0_58,?_⟩
  refine ⟨rfl,by decide,sq_0_59,?_⟩
  refine ⟨rfl,by decide,sq_0_60,?_⟩
  refine ⟨rfl,by decide,sq_0_61,?_⟩
  refine ⟨rfl,by decide,sq_0_62,?_⟩
  refine ⟨rfl,by decide,sq_0_63,?_⟩
  refine ⟨rfl,by decide,sq_0_64,?_⟩
  refine ⟨rfl,by decide,sq_0_65,?_⟩
  refine ⟨rfl,by decide,sq_0_66,?_⟩
  refine ⟨rfl,by decide,sq_0_67,?_⟩
  refine ⟨rfl,by decide,sq_0_68,?_⟩
  refine ⟨rfl,by decide,sq_0_69,?_⟩
  refine ⟨rfl,by decide,sq_0_70,?_⟩
  refine ⟨rfl,by decide,sq_0_71,?_⟩
  refine ⟨rfl,by decide,sq_0_72,?_⟩
  refine ⟨rfl,by decide,sq_0_73,?_⟩
  refine ⟨rfl,by decide,sq_0_74,?_⟩
  refine ⟨rfl,by decide,sq_0_75,?_⟩
  refine ⟨rfl,by decide,sq_0_76,?_⟩
  refine ⟨rfl,by decide,sq_0_77,?_⟩
  refine ⟨rfl,by decide,sq_0_78,?_⟩
  refine ⟨rfl,by decide,sq_0_79,?_⟩
  refine ⟨rfl,by decide,sq_0_80,?_⟩
  refine ⟨rfl,by decide,sq_0_81,?_⟩
  refine ⟨rfl,by decide,sq_0_82,?_⟩
  refine ⟨rfl,by decide,sq_0_83,?_⟩
  refine ⟨rfl,by decide,sq_0_84,?_⟩
  refine ⟨rfl,by decide,sq_0_85,?_⟩
  refine ⟨rfl,by decide,sq_0_86,?_⟩
  refine ⟨rfl,by decide,sq_0_87,?_⟩
  refine ⟨rfl,by decide,sq_0_88,?_⟩
  refine ⟨rfl,by decide,sq_0_89,?_⟩
  refine ⟨rfl,by decide,sq_0_90,?_⟩
  refine ⟨rfl,by decide,sq_0_91,?_⟩
  refine ⟨rfl,by decide,sq_0_92,?_⟩
  refine ⟨rfl,by decide,sq_0_93,?_⟩
  refine ⟨rfl,by decide,sq_0_94,?_⟩
  refine ⟨rfl,by decide,sq_0_95,?_⟩
  refine ⟨rfl,by decide,sq_0_96,?_⟩
  refine ⟨rfl,by decide,sq_0_97,?_⟩
  refine ⟨rfl,by decide,sq_0_98,?_⟩
  refine ⟨rfl,by decide,sq_0_99,?_⟩
  refine ⟨rfl,by decide,sq_0_100,?_⟩
  refine ⟨rfl,by decide,sq_0_101,?_⟩
  refine ⟨rfl,by decide,sq_0_102,?_⟩
  refine ⟨rfl,by decide,sq_0_103,?_⟩
  refine ⟨rfl,by decide,sq_0_104,?_⟩
  refine ⟨rfl,by decide,sq_0_105,?_⟩
  refine ⟨rfl,by decide,sq_0_106,?_⟩
  refine ⟨rfl,by decide,sq_0_107,?_⟩
  refine ⟨rfl,by decide,sq_0_108,?_⟩
  refine ⟨rfl,by decide,sq_0_109,?_⟩
  refine ⟨rfl,by decide,sq_0_110,?_⟩
  refine ⟨rfl,by decide,sq_0_111,?_⟩
  refine ⟨rfl,by decide,sq_0_112,?_⟩
  refine ⟨rfl,by decide,sq_0_113,?_⟩
  refine ⟨rfl,by decide,sq_0_114,?_⟩
  refine ⟨rfl,by decide,sq_0_115,?_⟩
  refine ⟨rfl,by decide,sq_0_116,?_⟩
  refine ⟨rfl,by decide,sq_0_117,?_⟩
  refine ⟨rfl,by decide,sq_0_118,?_⟩
  refine ⟨rfl,by decide,sq_0_119,?_⟩
  refine ⟨rfl,by decide,sq_0_120,?_⟩
  refine ⟨rfl,by decide,sq_0_121,?_⟩
  refine ⟨rfl,by decide,sq_0_122,?_⟩
  refine ⟨rfl,by decide,sq_0_123,?_⟩
  refine ⟨rfl,by decide,sq_0_124,?_⟩
  refine ⟨rfl,by decide,sq_0_125,?_⟩
  refine ⟨rfl,by decide,sq_0_126,?_⟩
  refine ⟨rfl,by decide,sq_0_127,?_⟩
  refine ⟨rfl,by decide,sq_0_128,?_⟩
  refine ⟨rfl,by decide,sq_0_129,?_⟩
  refine ⟨rfl,by decide,sq_0_130,?_⟩
  refine ⟨rfl,by decide,sq_0_131,?_⟩
  refine ⟨rfl,by decide,sq_0_132,?_⟩
  refine ⟨rfl,by decide,sq_0_133,?_⟩
  refine ⟨rfl,by decide,sq_0_134,?_⟩
  refine ⟨rfl,by decide,sq_0_135,?_⟩
  refine ⟨rfl,by decide,sq_0_136,?_⟩
  refine ⟨rfl,by decide,sq_0_137,?_⟩
  refine ⟨rfl,by decide,sq_0_138,?_⟩
  refine ⟨rfl,by decide,sq_0_139,?_⟩
  refine ⟨rfl,by decide,sq_0_140,?_⟩
  refine ⟨rfl,by decide,sq_0_141,?_⟩
  refine ⟨rfl,by decide,sq_0_142,?_⟩
  refine ⟨rfl,by decide,sq_0_143,?_⟩
  refine ⟨rfl,by decide,sq_0_144,?_⟩
  refine ⟨rfl,by decide,sq_0_145,?_⟩
  refine ⟨rfl,by decide,sq_0_146,?_⟩
  refine ⟨rfl,by decide,sq_0_147,?_⟩
  refine ⟨rfl,by decide,sq_0_148,?_⟩
  refine ⟨rfl,by decide,sq_0_149,?_⟩
  refine ⟨rfl,by decide,sq_0_150,?_⟩
  refine ⟨rfl,by decide,sq_0_151,?_⟩
  refine ⟨rfl,by decide,sq_0_152,?_⟩
  refine ⟨rfl,by decide,sq_0_153,?_⟩
  refine ⟨rfl,by decide,sq_0_154,?_⟩
  refine ⟨rfl,by decide,sq_0_155,?_⟩
  refine ⟨rfl,by decide,sq_0_156,?_⟩
  refine ⟨rfl,by decide,sq_0_157,?_⟩
  refine ⟨rfl,by decide,sq_0_158,?_⟩
  refine ⟨rfl,by decide,sq_0_159,?_⟩
  refine ⟨rfl,by decide,sq_0_160,?_⟩
  refine ⟨rfl,by decide,sq_0_161,?_⟩
  refine ⟨rfl,by decide,sq_0_162,?_⟩
  refine ⟨rfl,by decide,sq_0_163,?_⟩
  refine ⟨rfl,by decide,sq_0_164,?_⟩
  refine ⟨rfl,by decide,sq_0_165,?_⟩
  refine ⟨rfl,by decide,sq_0_166,?_⟩
  refine ⟨rfl,by decide,sq_0_167,?_⟩
  refine ⟨rfl,by decide,sq_0_168,?_⟩
  refine ⟨rfl,by decide,sq_0_169,?_⟩
  refine ⟨rfl,by decide,sq_0_170,?_⟩
  trivial
theorem endCells_0 : cellsEnd 4 cells_0=389017 := by decide +kernel
end JacobsthalFormal.V8Transfer.PrimeGap
