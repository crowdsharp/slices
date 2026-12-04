import V8PrimeGapCertificates
namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def cells_1 : List (ℕ×ℕ) := [(389017,390624), (390625,398160), (398161,410880), (410881,413448), (413449,418608), (418609,426408), (426409,434280), (434281,436920), (436921,452928), (452929,458328), (458329,466488), (466489,477480), (477481,491400), (491401,493038), (493039,502680), (502681,516960), (516961,524287), (524288,528528), (528529,531440), (531441,537288), (537289,546120), (546121,552048), (552049,564000), (564001,571786), (571787,573048), (573049,579120), (579121,591360), (591361,597528), (597529,619368), (619369,635208), (635209,654480), (654481,657720), (657721,674040), (674041,677328), (677329,683928), (683929,687240), (687241,703920), (703921,704968), (704969,707280), (707281,727608), (727609,734448), (734449,737880), (737881,744768), (744769,769128), (769129,776160), (776161,779688), (779689,786768), (786769,822648), (822649,823542), (823543,829920), (829921,844560), (844561,863040), (863041,877968), (877969,885480), (885481,896808), (896809,908208), (908209,912672), (912673,923520), (923521,935088), (935089,942840), (942841,954528), (954529,966288), (966289,982080), (982081,994008), (994009,1018080), (1018081,1026168), (1026169,1030300), (1030301,1038360), (1038361,1042440), (1042441,1048575), (1048576,1062960), (1062961,1067088), (1067089,1079520), (1079521,1092726), (1092727,1100400), (1100401,1104600), (1104601,1125720), (1125721,1129968), (1129969,1142760), (1142761,1181568), (1181569,1190280), (1190281,1194648), (1194649,1203408), (1203409,1216608), (1216609,1225042), (1225043,1229880), (1229881,1247688), (1247689,1261128), (1261129,1274640), (1274641,1295028), (1295029,1324800), (1324801,1329408), (1329409,1352568), (1352569,1371240), (1371241,1394760), (1394761,1408968), (1408969,1419856), (1419857,1423248), (1423249,1442400), (1442401,1442896), (1442897,1471368), (1471369,1481088), (1481089,1495728), (1495729,1510440), (1510441,1515360), (1515361,1530168), (1530169,1560000), (1560001,1585080), (1585081,1594322), (1594323,1630728), (1630729,1635840), (1635841,1646088), (1646089,1661520), (1661521,1666680), (1666681,1682208), (1682209,1692600), (1692601,1697808), (1697809,1708248), (1708249,1739760), (1739761,1745040), (1745041,1760928), (1760929,1771560), (1771561,1852320), (1852321,1868688), (1868689,1874160), (1874161,1885128), (1885129,1907160), (1907161,1953124), (1953125,1957200), (1957201,1985280), (1985281,2024928), (2024929,2036328), (2036329,2042040), (2042041,2048382), (2048383,2053488), (2053489,2070720), (2070721,2093808), (2093809,2097151), (2097152,2105400), (2105401,2111208), (2111209,2128680), (2128681,2163840), (2163841,2193360), (2193361,2199288), (2199289,2211168), (2211169,2217120), (2217121,2229048), (2229049,2247000), (2247001,2248090), (2248091,2283120), (2283121,2319528), (2319529,2343960), (2343961,2380848), (2380849,2399400), (2399401,2411808), (2411809,2430480), (2430481,2455488), (2455489,2468040), (2468041,2476098), (2476099,2493240), (2493241,2505888), (2505889,2550408), (2550409,2563200), (2563201,2571352), (2571353,2582448), (2582449,2588880), (2588881,2601768), (2601769,2621160), (2621161,2627640), (2627641,2647128), (2647129,2679768)]
private theorem sq_1_0 : (upperAt logRows 390624)^2<4*389017*10^36 := by
  rw [←upperFast_eq (b:=390624) validLogs (by decide)]
  decide +kernel
private theorem sq_1_1 : (upperAt logRows 398160)^2<4*390625*10^36 := by
  rw [←upperFast_eq (b:=398160) validLogs (by decide)]
  decide +kernel
private theorem sq_1_2 : (upperAt logRows 410880)^2<4*398161*10^36 := by
  rw [←upperFast_eq (b:=410880) validLogs (by decide)]
  decide +kernel
private theorem sq_1_3 : (upperAt logRows 413448)^2<4*410881*10^36 := by
  rw [←upperFast_eq (b:=413448) validLogs (by decide)]
  decide +kernel
private theorem sq_1_4 : (upperAt logRows 418608)^2<4*413449*10^36 := by
  rw [←upperFast_eq (b:=418608) validLogs (by decide)]
  decide +kernel
private theorem sq_1_5 : (upperAt logRows 426408)^2<4*418609*10^36 := by
  rw [←upperFast_eq (b:=426408) validLogs (by decide)]
  decide +kernel
private theorem sq_1_6 : (upperAt logRows 434280)^2<4*426409*10^36 := by
  rw [←upperFast_eq (b:=434280) validLogs (by decide)]
  decide +kernel
private theorem sq_1_7 : (upperAt logRows 436920)^2<4*434281*10^36 := by
  rw [←upperFast_eq (b:=436920) validLogs (by decide)]
  decide +kernel
private theorem sq_1_8 : (upperAt logRows 452928)^2<4*436921*10^36 := by
  rw [←upperFast_eq (b:=452928) validLogs (by decide)]
  decide +kernel
private theorem sq_1_9 : (upperAt logRows 458328)^2<4*452929*10^36 := by
  rw [←upperFast_eq (b:=458328) validLogs (by decide)]
  decide +kernel
private theorem sq_1_10 : (upperAt logRows 466488)^2<4*458329*10^36 := by
  rw [←upperFast_eq (b:=466488) validLogs (by decide)]
  decide +kernel
private theorem sq_1_11 : (upperAt logRows 477480)^2<4*466489*10^36 := by
  rw [←upperFast_eq (b:=477480) validLogs (by decide)]
  decide +kernel
private theorem sq_1_12 : (upperAt logRows 491400)^2<4*477481*10^36 := by
  rw [←upperFast_eq (b:=491400) validLogs (by decide)]
  decide +kernel
private theorem sq_1_13 : (upperAt logRows 493038)^2<4*491401*10^36 := by
  rw [←upperFast_eq (b:=493038) validLogs (by decide)]
  decide +kernel
private theorem sq_1_14 : (upperAt logRows 502680)^2<4*493039*10^36 := by
  rw [←upperFast_eq (b:=502680) validLogs (by decide)]
  decide +kernel
private theorem sq_1_15 : (upperAt logRows 516960)^2<4*502681*10^36 := by
  rw [←upperFast_eq (b:=516960) validLogs (by decide)]
  decide +kernel
private theorem sq_1_16 : (upperAt logRows 524287)^2<4*516961*10^36 := by
  rw [←upperFast_eq (b:=524287) validLogs (by decide)]
  decide +kernel
private theorem sq_1_17 : (upperAt logRows 528528)^2<4*524288*10^36 := by
  rw [←upperFast_eq (b:=528528) validLogs (by decide)]
  decide +kernel
private theorem sq_1_18 : (upperAt logRows 531440)^2<4*528529*10^36 := by
  rw [←upperFast_eq (b:=531440) validLogs (by decide)]
  decide +kernel
private theorem sq_1_19 : (upperAt logRows 537288)^2<4*531441*10^36 := by
  rw [←upperFast_eq (b:=537288) validLogs (by decide)]
  decide +kernel
private theorem sq_1_20 : (upperAt logRows 546120)^2<4*537289*10^36 := by
  rw [←upperFast_eq (b:=546120) validLogs (by decide)]
  decide +kernel
private theorem sq_1_21 : (upperAt logRows 552048)^2<4*546121*10^36 := by
  rw [←upperFast_eq (b:=552048) validLogs (by decide)]
  decide +kernel
private theorem sq_1_22 : (upperAt logRows 564000)^2<4*552049*10^36 := by
  rw [←upperFast_eq (b:=564000) validLogs (by decide)]
  decide +kernel
private theorem sq_1_23 : (upperAt logRows 571786)^2<4*564001*10^36 := by
  rw [←upperFast_eq (b:=571786) validLogs (by decide)]
  decide +kernel
private theorem sq_1_24 : (upperAt logRows 573048)^2<4*571787*10^36 := by
  rw [←upperFast_eq (b:=573048) validLogs (by decide)]
  decide +kernel
private theorem sq_1_25 : (upperAt logRows 579120)^2<4*573049*10^36 := by
  rw [←upperFast_eq (b:=579120) validLogs (by decide)]
  decide +kernel
private theorem sq_1_26 : (upperAt logRows 591360)^2<4*579121*10^36 := by
  rw [←upperFast_eq (b:=591360) validLogs (by decide)]
  decide +kernel
private theorem sq_1_27 : (upperAt logRows 597528)^2<4*591361*10^36 := by
  rw [←upperFast_eq (b:=597528) validLogs (by decide)]
  decide +kernel
private theorem sq_1_28 : (upperAt logRows 619368)^2<4*597529*10^36 := by
  rw [←upperFast_eq (b:=619368) validLogs (by decide)]
  decide +kernel
private theorem sq_1_29 : (upperAt logRows 635208)^2<4*619369*10^36 := by
  rw [←upperFast_eq (b:=635208) validLogs (by decide)]
  decide +kernel
private theorem sq_1_30 : (upperAt logRows 654480)^2<4*635209*10^36 := by
  rw [←upperFast_eq (b:=654480) validLogs (by decide)]
  decide +kernel
private theorem sq_1_31 : (upperAt logRows 657720)^2<4*654481*10^36 := by
  rw [←upperFast_eq (b:=657720) validLogs (by decide)]
  decide +kernel
private theorem sq_1_32 : (upperAt logRows 674040)^2<4*657721*10^36 := by
  rw [←upperFast_eq (b:=674040) validLogs (by decide)]
  decide +kernel
private theorem sq_1_33 : (upperAt logRows 677328)^2<4*674041*10^36 := by
  rw [←upperFast_eq (b:=677328) validLogs (by decide)]
  decide +kernel
private theorem sq_1_34 : (upperAt logRows 683928)^2<4*677329*10^36 := by
  rw [←upperFast_eq (b:=683928) validLogs (by decide)]
  decide +kernel
private theorem sq_1_35 : (upperAt logRows 687240)^2<4*683929*10^36 := by
  rw [←upperFast_eq (b:=687240) validLogs (by decide)]
  decide +kernel
private theorem sq_1_36 : (upperAt logRows 703920)^2<4*687241*10^36 := by
  rw [←upperFast_eq (b:=703920) validLogs (by decide)]
  decide +kernel
private theorem sq_1_37 : (upperAt logRows 704968)^2<4*703921*10^36 := by
  rw [←upperFast_eq (b:=704968) validLogs (by decide)]
  decide +kernel
private theorem sq_1_38 : (upperAt logRows 707280)^2<4*704969*10^36 := by
  rw [←upperFast_eq (b:=707280) validLogs (by decide)]
  decide +kernel
private theorem sq_1_39 : (upperAt logRows 727608)^2<4*707281*10^36 := by
  rw [←upperFast_eq (b:=727608) validLogs (by decide)]
  decide +kernel
private theorem sq_1_40 : (upperAt logRows 734448)^2<4*727609*10^36 := by
  rw [←upperFast_eq (b:=734448) validLogs (by decide)]
  decide +kernel
private theorem sq_1_41 : (upperAt logRows 737880)^2<4*734449*10^36 := by
  rw [←upperFast_eq (b:=737880) validLogs (by decide)]
  decide +kernel
private theorem sq_1_42 : (upperAt logRows 744768)^2<4*737881*10^36 := by
  rw [←upperFast_eq (b:=744768) validLogs (by decide)]
  decide +kernel
private theorem sq_1_43 : (upperAt logRows 769128)^2<4*744769*10^36 := by
  rw [←upperFast_eq (b:=769128) validLogs (by decide)]
  decide +kernel
private theorem sq_1_44 : (upperAt logRows 776160)^2<4*769129*10^36 := by
  rw [←upperFast_eq (b:=776160) validLogs (by decide)]
  decide +kernel
private theorem sq_1_45 : (upperAt logRows 779688)^2<4*776161*10^36 := by
  rw [←upperFast_eq (b:=779688) validLogs (by decide)]
  decide +kernel
private theorem sq_1_46 : (upperAt logRows 786768)^2<4*779689*10^36 := by
  rw [←upperFast_eq (b:=786768) validLogs (by decide)]
  decide +kernel
private theorem sq_1_47 : (upperAt logRows 822648)^2<4*786769*10^36 := by
  rw [←upperFast_eq (b:=822648) validLogs (by decide)]
  decide +kernel
private theorem sq_1_48 : (upperAt logRows 823542)^2<4*822649*10^36 := by
  rw [←upperFast_eq (b:=823542) validLogs (by decide)]
  decide +kernel
private theorem sq_1_49 : (upperAt logRows 829920)^2<4*823543*10^36 := by
  rw [←upperFast_eq (b:=829920) validLogs (by decide)]
  decide +kernel
private theorem sq_1_50 : (upperAt logRows 844560)^2<4*829921*10^36 := by
  rw [←upperFast_eq (b:=844560) validLogs (by decide)]
  decide +kernel
private theorem sq_1_51 : (upperAt logRows 863040)^2<4*844561*10^36 := by
  rw [←upperFast_eq (b:=863040) validLogs (by decide)]
  decide +kernel
private theorem sq_1_52 : (upperAt logRows 877968)^2<4*863041*10^36 := by
  rw [←upperFast_eq (b:=877968) validLogs (by decide)]
  decide +kernel
private theorem sq_1_53 : (upperAt logRows 885480)^2<4*877969*10^36 := by
  rw [←upperFast_eq (b:=885480) validLogs (by decide)]
  decide +kernel
private theorem sq_1_54 : (upperAt logRows 896808)^2<4*885481*10^36 := by
  rw [←upperFast_eq (b:=896808) validLogs (by decide)]
  decide +kernel
private theorem sq_1_55 : (upperAt logRows 908208)^2<4*896809*10^36 := by
  rw [←upperFast_eq (b:=908208) validLogs (by decide)]
  decide +kernel
private theorem sq_1_56 : (upperAt logRows 912672)^2<4*908209*10^36 := by
  rw [←upperFast_eq (b:=912672) validLogs (by decide)]
  decide +kernel
private theorem sq_1_57 : (upperAt logRows 923520)^2<4*912673*10^36 := by
  rw [←upperFast_eq (b:=923520) validLogs (by decide)]
  decide +kernel
private theorem sq_1_58 : (upperAt logRows 935088)^2<4*923521*10^36 := by
  rw [←upperFast_eq (b:=935088) validLogs (by decide)]
  decide +kernel
private theorem sq_1_59 : (upperAt logRows 942840)^2<4*935089*10^36 := by
  rw [←upperFast_eq (b:=942840) validLogs (by decide)]
  decide +kernel
private theorem sq_1_60 : (upperAt logRows 954528)^2<4*942841*10^36 := by
  rw [←upperFast_eq (b:=954528) validLogs (by decide)]
  decide +kernel
private theorem sq_1_61 : (upperAt logRows 966288)^2<4*954529*10^36 := by
  rw [←upperFast_eq (b:=966288) validLogs (by decide)]
  decide +kernel
private theorem sq_1_62 : (upperAt logRows 982080)^2<4*966289*10^36 := by
  rw [←upperFast_eq (b:=982080) validLogs (by decide)]
  decide +kernel
private theorem sq_1_63 : (upperAt logRows 994008)^2<4*982081*10^36 := by
  rw [←upperFast_eq (b:=994008) validLogs (by decide)]
  decide +kernel
private theorem sq_1_64 : (upperAt logRows 1018080)^2<4*994009*10^36 := by
  rw [←upperFast_eq (b:=1018080) validLogs (by decide)]
  decide +kernel
private theorem sq_1_65 : (upperAt logRows 1026168)^2<4*1018081*10^36 := by
  rw [←upperFast_eq (b:=1026168) validLogs (by decide)]
  decide +kernel
private theorem sq_1_66 : (upperAt logRows 1030300)^2<4*1026169*10^36 := by
  rw [←upperFast_eq (b:=1030300) validLogs (by decide)]
  decide +kernel
private theorem sq_1_67 : (upperAt logRows 1038360)^2<4*1030301*10^36 := by
  rw [←upperFast_eq (b:=1038360) validLogs (by decide)]
  decide +kernel
private theorem sq_1_68 : (upperAt logRows 1042440)^2<4*1038361*10^36 := by
  rw [←upperFast_eq (b:=1042440) validLogs (by decide)]
  decide +kernel
private theorem sq_1_69 : (upperAt logRows 1048575)^2<4*1042441*10^36 := by
  rw [←upperFast_eq (b:=1048575) validLogs (by decide)]
  decide +kernel
private theorem sq_1_70 : (upperAt logRows 1062960)^2<4*1048576*10^36 := by
  rw [←upperFast_eq (b:=1062960) validLogs (by decide)]
  decide +kernel
private theorem sq_1_71 : (upperAt logRows 1067088)^2<4*1062961*10^36 := by
  rw [←upperFast_eq (b:=1067088) validLogs (by decide)]
  decide +kernel
private theorem sq_1_72 : (upperAt logRows 1079520)^2<4*1067089*10^36 := by
  rw [←upperFast_eq (b:=1079520) validLogs (by decide)]
  decide +kernel
private theorem sq_1_73 : (upperAt logRows 1092726)^2<4*1079521*10^36 := by
  rw [←upperFast_eq (b:=1092726) validLogs (by decide)]
  decide +kernel
private theorem sq_1_74 : (upperAt logRows 1100400)^2<4*1092727*10^36 := by
  rw [←upperFast_eq (b:=1100400) validLogs (by decide)]
  decide +kernel
private theorem sq_1_75 : (upperAt logRows 1104600)^2<4*1100401*10^36 := by
  rw [←upperFast_eq (b:=1104600) validLogs (by decide)]
  decide +kernel
private theorem sq_1_76 : (upperAt logRows 1125720)^2<4*1104601*10^36 := by
  rw [←upperFast_eq (b:=1125720) validLogs (by decide)]
  decide +kernel
private theorem sq_1_77 : (upperAt logRows 1129968)^2<4*1125721*10^36 := by
  rw [←upperFast_eq (b:=1129968) validLogs (by decide)]
  decide +kernel
private theorem sq_1_78 : (upperAt logRows 1142760)^2<4*1129969*10^36 := by
  rw [←upperFast_eq (b:=1142760) validLogs (by decide)]
  decide +kernel
private theorem sq_1_79 : (upperAt logRows 1181568)^2<4*1142761*10^36 := by
  rw [←upperFast_eq (b:=1181568) validLogs (by decide)]
  decide +kernel
private theorem sq_1_80 : (upperAt logRows 1190280)^2<4*1181569*10^36 := by
  rw [←upperFast_eq (b:=1190280) validLogs (by decide)]
  decide +kernel
private theorem sq_1_81 : (upperAt logRows 1194648)^2<4*1190281*10^36 := by
  rw [←upperFast_eq (b:=1194648) validLogs (by decide)]
  decide +kernel
private theorem sq_1_82 : (upperAt logRows 1203408)^2<4*1194649*10^36 := by
  rw [←upperFast_eq (b:=1203408) validLogs (by decide)]
  decide +kernel
private theorem sq_1_83 : (upperAt logRows 1216608)^2<4*1203409*10^36 := by
  rw [←upperFast_eq (b:=1216608) validLogs (by decide)]
  decide +kernel
private theorem sq_1_84 : (upperAt logRows 1225042)^2<4*1216609*10^36 := by
  rw [←upperFast_eq (b:=1225042) validLogs (by decide)]
  decide +kernel
private theorem sq_1_85 : (upperAt logRows 1229880)^2<4*1225043*10^36 := by
  rw [←upperFast_eq (b:=1229880) validLogs (by decide)]
  decide +kernel
private theorem sq_1_86 : (upperAt logRows 1247688)^2<4*1229881*10^36 := by
  rw [←upperFast_eq (b:=1247688) validLogs (by decide)]
  decide +kernel
private theorem sq_1_87 : (upperAt logRows 1261128)^2<4*1247689*10^36 := by
  rw [←upperFast_eq (b:=1261128) validLogs (by decide)]
  decide +kernel
private theorem sq_1_88 : (upperAt logRows 1274640)^2<4*1261129*10^36 := by
  rw [←upperFast_eq (b:=1274640) validLogs (by decide)]
  decide +kernel
private theorem sq_1_89 : (upperAt logRows 1295028)^2<4*1274641*10^36 := by
  rw [←upperFast_eq (b:=1295028) validLogs (by decide)]
  decide +kernel
private theorem sq_1_90 : (upperAt logRows 1324800)^2<4*1295029*10^36 := by
  rw [←upperFast_eq (b:=1324800) validLogs (by decide)]
  decide +kernel
private theorem sq_1_91 : (upperAt logRows 1329408)^2<4*1324801*10^36 := by
  rw [←upperFast_eq (b:=1329408) validLogs (by decide)]
  decide +kernel
private theorem sq_1_92 : (upperAt logRows 1352568)^2<4*1329409*10^36 := by
  rw [←upperFast_eq (b:=1352568) validLogs (by decide)]
  decide +kernel
private theorem sq_1_93 : (upperAt logRows 1371240)^2<4*1352569*10^36 := by
  rw [←upperFast_eq (b:=1371240) validLogs (by decide)]
  decide +kernel
private theorem sq_1_94 : (upperAt logRows 1394760)^2<4*1371241*10^36 := by
  rw [←upperFast_eq (b:=1394760) validLogs (by decide)]
  decide +kernel
private theorem sq_1_95 : (upperAt logRows 1408968)^2<4*1394761*10^36 := by
  rw [←upperFast_eq (b:=1408968) validLogs (by decide)]
  decide +kernel
private theorem sq_1_96 : (upperAt logRows 1419856)^2<4*1408969*10^36 := by
  rw [←upperFast_eq (b:=1419856) validLogs (by decide)]
  decide +kernel
private theorem sq_1_97 : (upperAt logRows 1423248)^2<4*1419857*10^36 := by
  rw [←upperFast_eq (b:=1423248) validLogs (by decide)]
  decide +kernel
private theorem sq_1_98 : (upperAt logRows 1442400)^2<4*1423249*10^36 := by
  rw [←upperFast_eq (b:=1442400) validLogs (by decide)]
  decide +kernel
private theorem sq_1_99 : (upperAt logRows 1442896)^2<4*1442401*10^36 := by
  rw [←upperFast_eq (b:=1442896) validLogs (by decide)]
  decide +kernel
private theorem sq_1_100 : (upperAt logRows 1471368)^2<4*1442897*10^36 := by
  rw [←upperFast_eq (b:=1471368) validLogs (by decide)]
  decide +kernel
private theorem sq_1_101 : (upperAt logRows 1481088)^2<4*1471369*10^36 := by
  rw [←upperFast_eq (b:=1481088) validLogs (by decide)]
  decide +kernel
private theorem sq_1_102 : (upperAt logRows 1495728)^2<4*1481089*10^36 := by
  rw [←upperFast_eq (b:=1495728) validLogs (by decide)]
  decide +kernel
private theorem sq_1_103 : (upperAt logRows 1510440)^2<4*1495729*10^36 := by
  rw [←upperFast_eq (b:=1510440) validLogs (by decide)]
  decide +kernel
private theorem sq_1_104 : (upperAt logRows 1515360)^2<4*1510441*10^36 := by
  rw [←upperFast_eq (b:=1515360) validLogs (by decide)]
  decide +kernel
private theorem sq_1_105 : (upperAt logRows 1530168)^2<4*1515361*10^36 := by
  rw [←upperFast_eq (b:=1530168) validLogs (by decide)]
  decide +kernel
private theorem sq_1_106 : (upperAt logRows 1560000)^2<4*1530169*10^36 := by
  rw [←upperFast_eq (b:=1560000) validLogs (by decide)]
  decide +kernel
private theorem sq_1_107 : (upperAt logRows 1585080)^2<4*1560001*10^36 := by
  rw [←upperFast_eq (b:=1585080) validLogs (by decide)]
  decide +kernel
private theorem sq_1_108 : (upperAt logRows 1594322)^2<4*1585081*10^36 := by
  rw [←upperFast_eq (b:=1594322) validLogs (by decide)]
  decide +kernel
private theorem sq_1_109 : (upperAt logRows 1630728)^2<4*1594323*10^36 := by
  rw [←upperFast_eq (b:=1630728) validLogs (by decide)]
  decide +kernel
private theorem sq_1_110 : (upperAt logRows 1635840)^2<4*1630729*10^36 := by
  rw [←upperFast_eq (b:=1635840) validLogs (by decide)]
  decide +kernel
private theorem sq_1_111 : (upperAt logRows 1646088)^2<4*1635841*10^36 := by
  rw [←upperFast_eq (b:=1646088) validLogs (by decide)]
  decide +kernel
private theorem sq_1_112 : (upperAt logRows 1661520)^2<4*1646089*10^36 := by
  rw [←upperFast_eq (b:=1661520) validLogs (by decide)]
  decide +kernel
private theorem sq_1_113 : (upperAt logRows 1666680)^2<4*1661521*10^36 := by
  rw [←upperFast_eq (b:=1666680) validLogs (by decide)]
  decide +kernel
private theorem sq_1_114 : (upperAt logRows 1682208)^2<4*1666681*10^36 := by
  rw [←upperFast_eq (b:=1682208) validLogs (by decide)]
  decide +kernel
private theorem sq_1_115 : (upperAt logRows 1692600)^2<4*1682209*10^36 := by
  rw [←upperFast_eq (b:=1692600) validLogs (by decide)]
  decide +kernel
private theorem sq_1_116 : (upperAt logRows 1697808)^2<4*1692601*10^36 := by
  rw [←upperFast_eq (b:=1697808) validLogs (by decide)]
  decide +kernel
private theorem sq_1_117 : (upperAt logRows 1708248)^2<4*1697809*10^36 := by
  rw [←upperFast_eq (b:=1708248) validLogs (by decide)]
  decide +kernel
private theorem sq_1_118 : (upperAt logRows 1739760)^2<4*1708249*10^36 := by
  rw [←upperFast_eq (b:=1739760) validLogs (by decide)]
  decide +kernel
private theorem sq_1_119 : (upperAt logRows 1745040)^2<4*1739761*10^36 := by
  rw [←upperFast_eq (b:=1745040) validLogs (by decide)]
  decide +kernel
private theorem sq_1_120 : (upperAt logRows 1760928)^2<4*1745041*10^36 := by
  rw [←upperFast_eq (b:=1760928) validLogs (by decide)]
  decide +kernel
private theorem sq_1_121 : (upperAt logRows 1771560)^2<4*1760929*10^36 := by
  rw [←upperFast_eq (b:=1771560) validLogs (by decide)]
  decide +kernel
private theorem sq_1_122 : (upperAt logRows 1852320)^2<4*1771561*10^36 := by
  rw [←upperFast_eq (b:=1852320) validLogs (by decide)]
  decide +kernel
private theorem sq_1_123 : (upperAt logRows 1868688)^2<4*1852321*10^36 := by
  rw [←upperFast_eq (b:=1868688) validLogs (by decide)]
  decide +kernel
private theorem sq_1_124 : (upperAt logRows 1874160)^2<4*1868689*10^36 := by
  rw [←upperFast_eq (b:=1874160) validLogs (by decide)]
  decide +kernel
private theorem sq_1_125 : (upperAt logRows 1885128)^2<4*1874161*10^36 := by
  rw [←upperFast_eq (b:=1885128) validLogs (by decide)]
  decide +kernel
private theorem sq_1_126 : (upperAt logRows 1907160)^2<4*1885129*10^36 := by
  rw [←upperFast_eq (b:=1907160) validLogs (by decide)]
  decide +kernel
private theorem sq_1_127 : (upperAt logRows 1953124)^2<4*1907161*10^36 := by
  rw [←upperFast_eq (b:=1953124) validLogs (by decide)]
  decide +kernel
private theorem sq_1_128 : (upperAt logRows 1957200)^2<4*1953125*10^36 := by
  rw [←upperFast_eq (b:=1957200) validLogs (by decide)]
  decide +kernel
private theorem sq_1_129 : (upperAt logRows 1985280)^2<4*1957201*10^36 := by
  rw [←upperFast_eq (b:=1985280) validLogs (by decide)]
  decide +kernel
private theorem sq_1_130 : (upperAt logRows 2024928)^2<4*1985281*10^36 := by
  rw [←upperFast_eq (b:=2024928) validLogs (by decide)]
  decide +kernel
private theorem sq_1_131 : (upperAt logRows 2036328)^2<4*2024929*10^36 := by
  rw [←upperFast_eq (b:=2036328) validLogs (by decide)]
  decide +kernel
private theorem sq_1_132 : (upperAt logRows 2042040)^2<4*2036329*10^36 := by
  rw [←upperFast_eq (b:=2042040) validLogs (by decide)]
  decide +kernel
private theorem sq_1_133 : (upperAt logRows 2048382)^2<4*2042041*10^36 := by
  rw [←upperFast_eq (b:=2048382) validLogs (by decide)]
  decide +kernel
private theorem sq_1_134 : (upperAt logRows 2053488)^2<4*2048383*10^36 := by
  rw [←upperFast_eq (b:=2053488) validLogs (by decide)]
  decide +kernel
private theorem sq_1_135 : (upperAt logRows 2070720)^2<4*2053489*10^36 := by
  rw [←upperFast_eq (b:=2070720) validLogs (by decide)]
  decide +kernel
private theorem sq_1_136 : (upperAt logRows 2093808)^2<4*2070721*10^36 := by
  rw [←upperFast_eq (b:=2093808) validLogs (by decide)]
  decide +kernel
private theorem sq_1_137 : (upperAt logRows 2097151)^2<4*2093809*10^36 := by
  rw [←upperFast_eq (b:=2097151) validLogs (by decide)]
  decide +kernel
private theorem sq_1_138 : (upperAt logRows 2105400)^2<4*2097152*10^36 := by
  rw [←upperFast_eq (b:=2105400) validLogs (by decide)]
  decide +kernel
private theorem sq_1_139 : (upperAt logRows 2111208)^2<4*2105401*10^36 := by
  rw [←upperFast_eq (b:=2111208) validLogs (by decide)]
  decide +kernel
private theorem sq_1_140 : (upperAt logRows 2128680)^2<4*2111209*10^36 := by
  rw [←upperFast_eq (b:=2128680) validLogs (by decide)]
  decide +kernel
private theorem sq_1_141 : (upperAt logRows 2163840)^2<4*2128681*10^36 := by
  rw [←upperFast_eq (b:=2163840) validLogs (by decide)]
  decide +kernel
private theorem sq_1_142 : (upperAt logRows 2193360)^2<4*2163841*10^36 := by
  rw [←upperFast_eq (b:=2193360) validLogs (by decide)]
  decide +kernel
private theorem sq_1_143 : (upperAt logRows 2199288)^2<4*2193361*10^36 := by
  rw [←upperFast_eq (b:=2199288) validLogs (by decide)]
  decide +kernel
private theorem sq_1_144 : (upperAt logRows 2211168)^2<4*2199289*10^36 := by
  rw [←upperFast_eq (b:=2211168) validLogs (by decide)]
  decide +kernel
private theorem sq_1_145 : (upperAt logRows 2217120)^2<4*2211169*10^36 := by
  rw [←upperFast_eq (b:=2217120) validLogs (by decide)]
  decide +kernel
private theorem sq_1_146 : (upperAt logRows 2229048)^2<4*2217121*10^36 := by
  rw [←upperFast_eq (b:=2229048) validLogs (by decide)]
  decide +kernel
private theorem sq_1_147 : (upperAt logRows 2247000)^2<4*2229049*10^36 := by
  rw [←upperFast_eq (b:=2247000) validLogs (by decide)]
  decide +kernel
private theorem sq_1_148 : (upperAt logRows 2248090)^2<4*2247001*10^36 := by
  rw [←upperFast_eq (b:=2248090) validLogs (by decide)]
  decide +kernel
private theorem sq_1_149 : (upperAt logRows 2283120)^2<4*2248091*10^36 := by
  rw [←upperFast_eq (b:=2283120) validLogs (by decide)]
  decide +kernel
private theorem sq_1_150 : (upperAt logRows 2319528)^2<4*2283121*10^36 := by
  rw [←upperFast_eq (b:=2319528) validLogs (by decide)]
  decide +kernel
private theorem sq_1_151 : (upperAt logRows 2343960)^2<4*2319529*10^36 := by
  rw [←upperFast_eq (b:=2343960) validLogs (by decide)]
  decide +kernel
private theorem sq_1_152 : (upperAt logRows 2380848)^2<4*2343961*10^36 := by
  rw [←upperFast_eq (b:=2380848) validLogs (by decide)]
  decide +kernel
private theorem sq_1_153 : (upperAt logRows 2399400)^2<4*2380849*10^36 := by
  rw [←upperFast_eq (b:=2399400) validLogs (by decide)]
  decide +kernel
private theorem sq_1_154 : (upperAt logRows 2411808)^2<4*2399401*10^36 := by
  rw [←upperFast_eq (b:=2411808) validLogs (by decide)]
  decide +kernel
private theorem sq_1_155 : (upperAt logRows 2430480)^2<4*2411809*10^36 := by
  rw [←upperFast_eq (b:=2430480) validLogs (by decide)]
  decide +kernel
private theorem sq_1_156 : (upperAt logRows 2455488)^2<4*2430481*10^36 := by
  rw [←upperFast_eq (b:=2455488) validLogs (by decide)]
  decide +kernel
private theorem sq_1_157 : (upperAt logRows 2468040)^2<4*2455489*10^36 := by
  rw [←upperFast_eq (b:=2468040) validLogs (by decide)]
  decide +kernel
private theorem sq_1_158 : (upperAt logRows 2476098)^2<4*2468041*10^36 := by
  rw [←upperFast_eq (b:=2476098) validLogs (by decide)]
  decide +kernel
private theorem sq_1_159 : (upperAt logRows 2493240)^2<4*2476099*10^36 := by
  rw [←upperFast_eq (b:=2493240) validLogs (by decide)]
  decide +kernel
private theorem sq_1_160 : (upperAt logRows 2505888)^2<4*2493241*10^36 := by
  rw [←upperFast_eq (b:=2505888) validLogs (by decide)]
  decide +kernel
private theorem sq_1_161 : (upperAt logRows 2550408)^2<4*2505889*10^36 := by
  rw [←upperFast_eq (b:=2550408) validLogs (by decide)]
  decide +kernel
private theorem sq_1_162 : (upperAt logRows 2563200)^2<4*2550409*10^36 := by
  rw [←upperFast_eq (b:=2563200) validLogs (by decide)]
  decide +kernel
private theorem sq_1_163 : (upperAt logRows 2571352)^2<4*2563201*10^36 := by
  rw [←upperFast_eq (b:=2571352) validLogs (by decide)]
  decide +kernel
private theorem sq_1_164 : (upperAt logRows 2582448)^2<4*2571353*10^36 := by
  rw [←upperFast_eq (b:=2582448) validLogs (by decide)]
  decide +kernel
private theorem sq_1_165 : (upperAt logRows 2588880)^2<4*2582449*10^36 := by
  rw [←upperFast_eq (b:=2588880) validLogs (by decide)]
  decide +kernel
private theorem sq_1_166 : (upperAt logRows 2601768)^2<4*2588881*10^36 := by
  rw [←upperFast_eq (b:=2601768) validLogs (by decide)]
  decide +kernel
private theorem sq_1_167 : (upperAt logRows 2621160)^2<4*2601769*10^36 := by
  rw [←upperFast_eq (b:=2621160) validLogs (by decide)]
  decide +kernel
private theorem sq_1_168 : (upperAt logRows 2627640)^2<4*2621161*10^36 := by
  rw [←upperFast_eq (b:=2627640) validLogs (by decide)]
  decide +kernel
private theorem sq_1_169 : (upperAt logRows 2647128)^2<4*2627641*10^36 := by
  rw [←upperFast_eq (b:=2647128) validLogs (by decide)]
  decide +kernel
private theorem sq_1_170 : (upperAt logRows 2679768)^2<4*2647129*10^36 := by
  rw [←upperFast_eq (b:=2679768) validLogs (by decide)]
  decide +kernel
theorem checkedCells_1 : CellsValid logRows 389017 cells_1 := by
  refine ⟨rfl,by decide,sq_1_0,?_⟩
  refine ⟨rfl,by decide,sq_1_1,?_⟩
  refine ⟨rfl,by decide,sq_1_2,?_⟩
  refine ⟨rfl,by decide,sq_1_3,?_⟩
  refine ⟨rfl,by decide,sq_1_4,?_⟩
  refine ⟨rfl,by decide,sq_1_5,?_⟩
  refine ⟨rfl,by decide,sq_1_6,?_⟩
  refine ⟨rfl,by decide,sq_1_7,?_⟩
  refine ⟨rfl,by decide,sq_1_8,?_⟩
  refine ⟨rfl,by decide,sq_1_9,?_⟩
  refine ⟨rfl,by decide,sq_1_10,?_⟩
  refine ⟨rfl,by decide,sq_1_11,?_⟩
  refine ⟨rfl,by decide,sq_1_12,?_⟩
  refine ⟨rfl,by decide,sq_1_13,?_⟩
  refine ⟨rfl,by decide,sq_1_14,?_⟩
  refine ⟨rfl,by decide,sq_1_15,?_⟩
  refine ⟨rfl,by decide,sq_1_16,?_⟩
  refine ⟨rfl,by decide,sq_1_17,?_⟩
  refine ⟨rfl,by decide,sq_1_18,?_⟩
  refine ⟨rfl,by decide,sq_1_19,?_⟩
  refine ⟨rfl,by decide,sq_1_20,?_⟩
  refine ⟨rfl,by decide,sq_1_21,?_⟩
  refine ⟨rfl,by decide,sq_1_22,?_⟩
  refine ⟨rfl,by decide,sq_1_23,?_⟩
  refine ⟨rfl,by decide,sq_1_24,?_⟩
  refine ⟨rfl,by decide,sq_1_25,?_⟩
  refine ⟨rfl,by decide,sq_1_26,?_⟩
  refine ⟨rfl,by decide,sq_1_27,?_⟩
  refine ⟨rfl,by decide,sq_1_28,?_⟩
  refine ⟨rfl,by decide,sq_1_29,?_⟩
  refine ⟨rfl,by decide,sq_1_30,?_⟩
  refine ⟨rfl,by decide,sq_1_31,?_⟩
  refine ⟨rfl,by decide,sq_1_32,?_⟩
  refine ⟨rfl,by decide,sq_1_33,?_⟩
  refine ⟨rfl,by decide,sq_1_34,?_⟩
  refine ⟨rfl,by decide,sq_1_35,?_⟩
  refine ⟨rfl,by decide,sq_1_36,?_⟩
  refine ⟨rfl,by decide,sq_1_37,?_⟩
  refine ⟨rfl,by decide,sq_1_38,?_⟩
  refine ⟨rfl,by decide,sq_1_39,?_⟩
  refine ⟨rfl,by decide,sq_1_40,?_⟩
  refine ⟨rfl,by decide,sq_1_41,?_⟩
  refine ⟨rfl,by decide,sq_1_42,?_⟩
  refine ⟨rfl,by decide,sq_1_43,?_⟩
  refine ⟨rfl,by decide,sq_1_44,?_⟩
  refine ⟨rfl,by decide,sq_1_45,?_⟩
  refine ⟨rfl,by decide,sq_1_46,?_⟩
  refine ⟨rfl,by decide,sq_1_47,?_⟩
  refine ⟨rfl,by decide,sq_1_48,?_⟩
  refine ⟨rfl,by decide,sq_1_49,?_⟩
  refine ⟨rfl,by decide,sq_1_50,?_⟩
  refine ⟨rfl,by decide,sq_1_51,?_⟩
  refine ⟨rfl,by decide,sq_1_52,?_⟩
  refine ⟨rfl,by decide,sq_1_53,?_⟩
  refine ⟨rfl,by decide,sq_1_54,?_⟩
  refine ⟨rfl,by decide,sq_1_55,?_⟩
  refine ⟨rfl,by decide,sq_1_56,?_⟩
  refine ⟨rfl,by decide,sq_1_57,?_⟩
  refine ⟨rfl,by decide,sq_1_58,?_⟩
  refine ⟨rfl,by decide,sq_1_59,?_⟩
  refine ⟨rfl,by decide,sq_1_60,?_⟩
  refine ⟨rfl,by decide,sq_1_61,?_⟩
  refine ⟨rfl,by decide,sq_1_62,?_⟩
  refine ⟨rfl,by decide,sq_1_63,?_⟩
  refine ⟨rfl,by decide,sq_1_64,?_⟩
  refine ⟨rfl,by decide,sq_1_65,?_⟩
  refine ⟨rfl,by decide,sq_1_66,?_⟩
  refine ⟨rfl,by decide,sq_1_67,?_⟩
  refine ⟨rfl,by decide,sq_1_68,?_⟩
  refine ⟨rfl,by decide,sq_1_69,?_⟩
  refine ⟨rfl,by decide,sq_1_70,?_⟩
  refine ⟨rfl,by decide,sq_1_71,?_⟩
  refine ⟨rfl,by decide,sq_1_72,?_⟩
  refine ⟨rfl,by decide,sq_1_73,?_⟩
  refine ⟨rfl,by decide,sq_1_74,?_⟩
  refine ⟨rfl,by decide,sq_1_75,?_⟩
  refine ⟨rfl,by decide,sq_1_76,?_⟩
  refine ⟨rfl,by decide,sq_1_77,?_⟩
  refine ⟨rfl,by decide,sq_1_78,?_⟩
  refine ⟨rfl,by decide,sq_1_79,?_⟩
  refine ⟨rfl,by decide,sq_1_80,?_⟩
  refine ⟨rfl,by decide,sq_1_81,?_⟩
  refine ⟨rfl,by decide,sq_1_82,?_⟩
  refine ⟨rfl,by decide,sq_1_83,?_⟩
  refine ⟨rfl,by decide,sq_1_84,?_⟩
  refine ⟨rfl,by decide,sq_1_85,?_⟩
  refine ⟨rfl,by decide,sq_1_86,?_⟩
  refine ⟨rfl,by decide,sq_1_87,?_⟩
  refine ⟨rfl,by decide,sq_1_88,?_⟩
  refine ⟨rfl,by decide,sq_1_89,?_⟩
  refine ⟨rfl,by decide,sq_1_90,?_⟩
  refine ⟨rfl,by decide,sq_1_91,?_⟩
  refine ⟨rfl,by decide,sq_1_92,?_⟩
  refine ⟨rfl,by decide,sq_1_93,?_⟩
  refine ⟨rfl,by decide,sq_1_94,?_⟩
  refine ⟨rfl,by decide,sq_1_95,?_⟩
  refine ⟨rfl,by decide,sq_1_96,?_⟩
  refine ⟨rfl,by decide,sq_1_97,?_⟩
  refine ⟨rfl,by decide,sq_1_98,?_⟩
  refine ⟨rfl,by decide,sq_1_99,?_⟩
  refine ⟨rfl,by decide,sq_1_100,?_⟩
  refine ⟨rfl,by decide,sq_1_101,?_⟩
  refine ⟨rfl,by decide,sq_1_102,?_⟩
  refine ⟨rfl,by decide,sq_1_103,?_⟩
  refine ⟨rfl,by decide,sq_1_104,?_⟩
  refine ⟨rfl,by decide,sq_1_105,?_⟩
  refine ⟨rfl,by decide,sq_1_106,?_⟩
  refine ⟨rfl,by decide,sq_1_107,?_⟩
  refine ⟨rfl,by decide,sq_1_108,?_⟩
  refine ⟨rfl,by decide,sq_1_109,?_⟩
  refine ⟨rfl,by decide,sq_1_110,?_⟩
  refine ⟨rfl,by decide,sq_1_111,?_⟩
  refine ⟨rfl,by decide,sq_1_112,?_⟩
  refine ⟨rfl,by decide,sq_1_113,?_⟩
  refine ⟨rfl,by decide,sq_1_114,?_⟩
  refine ⟨rfl,by decide,sq_1_115,?_⟩
  refine ⟨rfl,by decide,sq_1_116,?_⟩
  refine ⟨rfl,by decide,sq_1_117,?_⟩
  refine ⟨rfl,by decide,sq_1_118,?_⟩
  refine ⟨rfl,by decide,sq_1_119,?_⟩
  refine ⟨rfl,by decide,sq_1_120,?_⟩
  refine ⟨rfl,by decide,sq_1_121,?_⟩
  refine ⟨rfl,by decide,sq_1_122,?_⟩
  refine ⟨rfl,by decide,sq_1_123,?_⟩
  refine ⟨rfl,by decide,sq_1_124,?_⟩
  refine ⟨rfl,by decide,sq_1_125,?_⟩
  refine ⟨rfl,by decide,sq_1_126,?_⟩
  refine ⟨rfl,by decide,sq_1_127,?_⟩
  refine ⟨rfl,by decide,sq_1_128,?_⟩
  refine ⟨rfl,by decide,sq_1_129,?_⟩
  refine ⟨rfl,by decide,sq_1_130,?_⟩
  refine ⟨rfl,by decide,sq_1_131,?_⟩
  refine ⟨rfl,by decide,sq_1_132,?_⟩
  refine ⟨rfl,by decide,sq_1_133,?_⟩
  refine ⟨rfl,by decide,sq_1_134,?_⟩
  refine ⟨rfl,by decide,sq_1_135,?_⟩
  refine ⟨rfl,by decide,sq_1_136,?_⟩
  refine ⟨rfl,by decide,sq_1_137,?_⟩
  refine ⟨rfl,by decide,sq_1_138,?_⟩
  refine ⟨rfl,by decide,sq_1_139,?_⟩
  refine ⟨rfl,by decide,sq_1_140,?_⟩
  refine ⟨rfl,by decide,sq_1_141,?_⟩
  refine ⟨rfl,by decide,sq_1_142,?_⟩
  refine ⟨rfl,by decide,sq_1_143,?_⟩
  refine ⟨rfl,by decide,sq_1_144,?_⟩
  refine ⟨rfl,by decide,sq_1_145,?_⟩
  refine ⟨rfl,by decide,sq_1_146,?_⟩
  refine ⟨rfl,by decide,sq_1_147,?_⟩
  refine ⟨rfl,by decide,sq_1_148,?_⟩
  refine ⟨rfl,by decide,sq_1_149,?_⟩
  refine ⟨rfl,by decide,sq_1_150,?_⟩
  refine ⟨rfl,by decide,sq_1_151,?_⟩
  refine ⟨rfl,by decide,sq_1_152,?_⟩
  refine ⟨rfl,by decide,sq_1_153,?_⟩
  refine ⟨rfl,by decide,sq_1_154,?_⟩
  refine ⟨rfl,by decide,sq_1_155,?_⟩
  refine ⟨rfl,by decide,sq_1_156,?_⟩
  refine ⟨rfl,by decide,sq_1_157,?_⟩
  refine ⟨rfl,by decide,sq_1_158,?_⟩
  refine ⟨rfl,by decide,sq_1_159,?_⟩
  refine ⟨rfl,by decide,sq_1_160,?_⟩
  refine ⟨rfl,by decide,sq_1_161,?_⟩
  refine ⟨rfl,by decide,sq_1_162,?_⟩
  refine ⟨rfl,by decide,sq_1_163,?_⟩
  refine ⟨rfl,by decide,sq_1_164,?_⟩
  refine ⟨rfl,by decide,sq_1_165,?_⟩
  refine ⟨rfl,by decide,sq_1_166,?_⟩
  refine ⟨rfl,by decide,sq_1_167,?_⟩
  refine ⟨rfl,by decide,sq_1_168,?_⟩
  refine ⟨rfl,by decide,sq_1_169,?_⟩
  refine ⟨rfl,by decide,sq_1_170,?_⟩
  trivial
theorem endCells_1 : cellsEnd 389017 cells_1=2679769 := by decide +kernel
end JacobsthalFormal.V8Transfer.PrimeGap
