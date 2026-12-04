import V8PrimeGapCertificates
namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def cells_3 : List (ℕ×ℕ) := [(7880599,7890480), (7890481,7946760), (7946761,8025888), (8025889,8048568), (8048569,8082648), (8082649,8128200), (8128201,8162448), (8162449,8185320), (8185321,8288640), (8288641,8334768), (8334769,8388607), (8388608,8392608), (8392609,8427408), (8427409,8462280), (8462281,8508888), (8508889,8567328), (8567329,8637720), (8637721,8720208), (8720209,8743848), (8743849,8779368), (8779369,8814960), (8814961,8826840), (8826841,8994000), (8994001,9006000), (9006001,9066120), (9066121,9114360), (9114361,9138528), (9138529,9223368), (9223369,9247680), (9247681,9296400), (9296401,9369720), (9369721,9393930), (9393931,9406488), (9406489,9480240), (9480241,9504888), (9504889,9541920), (9541921,9665880), (9665881,9728160), (9728161,9740640), (9740641,9765624), (9765625,9840768), (9840769,10004568), (10004569,10029888), (10029889,10042560), (10042561,10118760), (10118761,10156968), (10156969,10182480), (10182481,10259208), (10259209,10297680), (10297681,10349088), (10349089,10374840), (10374841,10426440), (10426441,10569000), (10569001,10582008), (10582009,10608048), (10608049,10621080), (10621081,10699440), (10699441,10883400), (10883401,10896600), (10896601,10936248), (10936249,10975968), (10975969,11015760), (11015761,11042328), (11042329,11082240), (11082241,11089566), (11089567,11095560), (11095561,11175648), (11175649,11202408), (11202409,11282880), (11282881,11296320), (11296321,11363640), (11363641,11377128), (11377129,11485320), (11485321,11498880), (11498881,11607648), (11607649,11648568), (11648569,11697082), (11697083,11785488), (11785489,11895600), (11895601,11950848), (11950849,11978520), (11978521,11992368), (11992369,12008988), (12008989,12020088), (12020089,12033960), (12033961,12117360), (12117361,12187080), (12187081,12243000), (12243001,12327120), (12327121,12369288), (12369289,12439728), (12439729,12453840), (12453841,12482088), (12482089,12524520), (12524521,12538680), (12538681,12581208), (12581209,12649336), (12649337,12652248), (12652249,12666480), (12666481,12752040), (12752041,12823560), (12823561,12837888), (12837889,12909648), (12909649,13010448), (13010449,13053768), (13053769,13082688), (13082689,13126128), (13126129,13184160), (13184161,13227768), (13227769,13271448), (13271449,13388280), (13388281,13476240), (13476241,13490928), (13490929,13520328), (13520329,13623480), (13623481,13651918), (13651919,13667808), (13667809,13697400), (13697401,13756680), (13756681,13830960), (13830961,13845840), (13845841,13890528), (13890529,13935288), (13935289,13980120), (13980121,13997520), (13997521,14145120), (14145121,14190288), (14190289,14205360), (14205361,14280840), (14280841,14348906), (14348907,14386848), (14386849,14417208), (14417209,14462808), (14462809,14600040), (14600041,14615328), (14615329,14691888), (14691889,14799408), (14799409,14830200), (14830201,14845608), (14845609,14922768), (14922769,15031128), (15031129,15062160), (15062161,15124320), (15124321,15264648), (15264649,15295920), (15295921,15342888), (15342889,15358560), (15358561,15389928), (15389929,15437040), (15437041,15452760), (15452761,15547248), (15547249,15578808), (15578809,15737088), (15737089,15813250), (15813251,15912120), (15912121,16008000), (16008001,16024008), (16024009,16056048), (16056049,16104168), (16104169,16152360), (16152361,16168440), (16168441,16216728), (16216729,16394400), (16394401,16410600), (16410601,16459248), (16459249,16589328), (16589329,16638240), (16638241,16736280), (16736281,16752648), (16752649,16777215), (16777216,16777216)]
private theorem sq_3_0 : (upperAt logRows 7890480)^2<4*7880599*10^36 := by
  rw [←upperFast_eq (b:=7890480) validLogs (by decide)]
  decide +kernel
private theorem sq_3_1 : (upperAt logRows 7946760)^2<4*7890481*10^36 := by
  rw [←upperFast_eq (b:=7946760) validLogs (by decide)]
  decide +kernel
private theorem sq_3_2 : (upperAt logRows 8025888)^2<4*7946761*10^36 := by
  rw [←upperFast_eq (b:=8025888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_3 : (upperAt logRows 8048568)^2<4*8025889*10^36 := by
  rw [←upperFast_eq (b:=8048568) validLogs (by decide)]
  decide +kernel
private theorem sq_3_4 : (upperAt logRows 8082648)^2<4*8048569*10^36 := by
  rw [←upperFast_eq (b:=8082648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_5 : (upperAt logRows 8128200)^2<4*8082649*10^36 := by
  rw [←upperFast_eq (b:=8128200) validLogs (by decide)]
  decide +kernel
private theorem sq_3_6 : (upperAt logRows 8162448)^2<4*8128201*10^36 := by
  rw [←upperFast_eq (b:=8162448) validLogs (by decide)]
  decide +kernel
private theorem sq_3_7 : (upperAt logRows 8185320)^2<4*8162449*10^36 := by
  rw [←upperFast_eq (b:=8185320) validLogs (by decide)]
  decide +kernel
private theorem sq_3_8 : (upperAt logRows 8288640)^2<4*8185321*10^36 := by
  rw [←upperFast_eq (b:=8288640) validLogs (by decide)]
  decide +kernel
private theorem sq_3_9 : (upperAt logRows 8334768)^2<4*8288641*10^36 := by
  rw [←upperFast_eq (b:=8334768) validLogs (by decide)]
  decide +kernel
private theorem sq_3_10 : (upperAt logRows 8388607)^2<4*8334769*10^36 := by
  rw [←upperFast_eq (b:=8388607) validLogs (by decide)]
  decide +kernel
private theorem sq_3_11 : (upperAt logRows 8392608)^2<4*8388608*10^36 := by
  rw [←upperFast_eq (b:=8392608) validLogs (by decide)]
  decide +kernel
private theorem sq_3_12 : (upperAt logRows 8427408)^2<4*8392609*10^36 := by
  rw [←upperFast_eq (b:=8427408) validLogs (by decide)]
  decide +kernel
private theorem sq_3_13 : (upperAt logRows 8462280)^2<4*8427409*10^36 := by
  rw [←upperFast_eq (b:=8462280) validLogs (by decide)]
  decide +kernel
private theorem sq_3_14 : (upperAt logRows 8508888)^2<4*8462281*10^36 := by
  rw [←upperFast_eq (b:=8508888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_15 : (upperAt logRows 8567328)^2<4*8508889*10^36 := by
  rw [←upperFast_eq (b:=8567328) validLogs (by decide)]
  decide +kernel
private theorem sq_3_16 : (upperAt logRows 8637720)^2<4*8567329*10^36 := by
  rw [←upperFast_eq (b:=8637720) validLogs (by decide)]
  decide +kernel
private theorem sq_3_17 : (upperAt logRows 8720208)^2<4*8637721*10^36 := by
  rw [←upperFast_eq (b:=8720208) validLogs (by decide)]
  decide +kernel
private theorem sq_3_18 : (upperAt logRows 8743848)^2<4*8720209*10^36 := by
  rw [←upperFast_eq (b:=8743848) validLogs (by decide)]
  decide +kernel
private theorem sq_3_19 : (upperAt logRows 8779368)^2<4*8743849*10^36 := by
  rw [←upperFast_eq (b:=8779368) validLogs (by decide)]
  decide +kernel
private theorem sq_3_20 : (upperAt logRows 8814960)^2<4*8779369*10^36 := by
  rw [←upperFast_eq (b:=8814960) validLogs (by decide)]
  decide +kernel
private theorem sq_3_21 : (upperAt logRows 8826840)^2<4*8814961*10^36 := by
  rw [←upperFast_eq (b:=8826840) validLogs (by decide)]
  decide +kernel
private theorem sq_3_22 : (upperAt logRows 8994000)^2<4*8826841*10^36 := by
  rw [←upperFast_eq (b:=8994000) validLogs (by decide)]
  decide +kernel
private theorem sq_3_23 : (upperAt logRows 9006000)^2<4*8994001*10^36 := by
  rw [←upperFast_eq (b:=9006000) validLogs (by decide)]
  decide +kernel
private theorem sq_3_24 : (upperAt logRows 9066120)^2<4*9006001*10^36 := by
  rw [←upperFast_eq (b:=9066120) validLogs (by decide)]
  decide +kernel
private theorem sq_3_25 : (upperAt logRows 9114360)^2<4*9066121*10^36 := by
  rw [←upperFast_eq (b:=9114360) validLogs (by decide)]
  decide +kernel
private theorem sq_3_26 : (upperAt logRows 9138528)^2<4*9114361*10^36 := by
  rw [←upperFast_eq (b:=9138528) validLogs (by decide)]
  decide +kernel
private theorem sq_3_27 : (upperAt logRows 9223368)^2<4*9138529*10^36 := by
  rw [←upperFast_eq (b:=9223368) validLogs (by decide)]
  decide +kernel
private theorem sq_3_28 : (upperAt logRows 9247680)^2<4*9223369*10^36 := by
  rw [←upperFast_eq (b:=9247680) validLogs (by decide)]
  decide +kernel
private theorem sq_3_29 : (upperAt logRows 9296400)^2<4*9247681*10^36 := by
  rw [←upperFast_eq (b:=9296400) validLogs (by decide)]
  decide +kernel
private theorem sq_3_30 : (upperAt logRows 9369720)^2<4*9296401*10^36 := by
  rw [←upperFast_eq (b:=9369720) validLogs (by decide)]
  decide +kernel
private theorem sq_3_31 : (upperAt logRows 9393930)^2<4*9369721*10^36 := by
  rw [←upperFast_eq (b:=9393930) validLogs (by decide)]
  decide +kernel
private theorem sq_3_32 : (upperAt logRows 9406488)^2<4*9393931*10^36 := by
  rw [←upperFast_eq (b:=9406488) validLogs (by decide)]
  decide +kernel
private theorem sq_3_33 : (upperAt logRows 9480240)^2<4*9406489*10^36 := by
  rw [←upperFast_eq (b:=9480240) validLogs (by decide)]
  decide +kernel
private theorem sq_3_34 : (upperAt logRows 9504888)^2<4*9480241*10^36 := by
  rw [←upperFast_eq (b:=9504888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_35 : (upperAt logRows 9541920)^2<4*9504889*10^36 := by
  rw [←upperFast_eq (b:=9541920) validLogs (by decide)]
  decide +kernel
private theorem sq_3_36 : (upperAt logRows 9665880)^2<4*9541921*10^36 := by
  rw [←upperFast_eq (b:=9665880) validLogs (by decide)]
  decide +kernel
private theorem sq_3_37 : (upperAt logRows 9728160)^2<4*9665881*10^36 := by
  rw [←upperFast_eq (b:=9728160) validLogs (by decide)]
  decide +kernel
private theorem sq_3_38 : (upperAt logRows 9740640)^2<4*9728161*10^36 := by
  rw [←upperFast_eq (b:=9740640) validLogs (by decide)]
  decide +kernel
private theorem sq_3_39 : (upperAt logRows 9765624)^2<4*9740641*10^36 := by
  rw [←upperFast_eq (b:=9765624) validLogs (by decide)]
  decide +kernel
private theorem sq_3_40 : (upperAt logRows 9840768)^2<4*9765625*10^36 := by
  rw [←upperFast_eq (b:=9840768) validLogs (by decide)]
  decide +kernel
private theorem sq_3_41 : (upperAt logRows 10004568)^2<4*9840769*10^36 := by
  rw [←upperFast_eq (b:=10004568) validLogs (by decide)]
  decide +kernel
private theorem sq_3_42 : (upperAt logRows 10029888)^2<4*10004569*10^36 := by
  rw [←upperFast_eq (b:=10029888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_43 : (upperAt logRows 10042560)^2<4*10029889*10^36 := by
  rw [←upperFast_eq (b:=10042560) validLogs (by decide)]
  decide +kernel
private theorem sq_3_44 : (upperAt logRows 10118760)^2<4*10042561*10^36 := by
  rw [←upperFast_eq (b:=10118760) validLogs (by decide)]
  decide +kernel
private theorem sq_3_45 : (upperAt logRows 10156968)^2<4*10118761*10^36 := by
  rw [←upperFast_eq (b:=10156968) validLogs (by decide)]
  decide +kernel
private theorem sq_3_46 : (upperAt logRows 10182480)^2<4*10156969*10^36 := by
  rw [←upperFast_eq (b:=10182480) validLogs (by decide)]
  decide +kernel
private theorem sq_3_47 : (upperAt logRows 10259208)^2<4*10182481*10^36 := by
  rw [←upperFast_eq (b:=10259208) validLogs (by decide)]
  decide +kernel
private theorem sq_3_48 : (upperAt logRows 10297680)^2<4*10259209*10^36 := by
  rw [←upperFast_eq (b:=10297680) validLogs (by decide)]
  decide +kernel
private theorem sq_3_49 : (upperAt logRows 10349088)^2<4*10297681*10^36 := by
  rw [←upperFast_eq (b:=10349088) validLogs (by decide)]
  decide +kernel
private theorem sq_3_50 : (upperAt logRows 10374840)^2<4*10349089*10^36 := by
  rw [←upperFast_eq (b:=10374840) validLogs (by decide)]
  decide +kernel
private theorem sq_3_51 : (upperAt logRows 10426440)^2<4*10374841*10^36 := by
  rw [←upperFast_eq (b:=10426440) validLogs (by decide)]
  decide +kernel
private theorem sq_3_52 : (upperAt logRows 10569000)^2<4*10426441*10^36 := by
  rw [←upperFast_eq (b:=10569000) validLogs (by decide)]
  decide +kernel
private theorem sq_3_53 : (upperAt logRows 10582008)^2<4*10569001*10^36 := by
  rw [←upperFast_eq (b:=10582008) validLogs (by decide)]
  decide +kernel
private theorem sq_3_54 : (upperAt logRows 10608048)^2<4*10582009*10^36 := by
  rw [←upperFast_eq (b:=10608048) validLogs (by decide)]
  decide +kernel
private theorem sq_3_55 : (upperAt logRows 10621080)^2<4*10608049*10^36 := by
  rw [←upperFast_eq (b:=10621080) validLogs (by decide)]
  decide +kernel
private theorem sq_3_56 : (upperAt logRows 10699440)^2<4*10621081*10^36 := by
  rw [←upperFast_eq (b:=10699440) validLogs (by decide)]
  decide +kernel
private theorem sq_3_57 : (upperAt logRows 10883400)^2<4*10699441*10^36 := by
  rw [←upperFast_eq (b:=10883400) validLogs (by decide)]
  decide +kernel
private theorem sq_3_58 : (upperAt logRows 10896600)^2<4*10883401*10^36 := by
  rw [←upperFast_eq (b:=10896600) validLogs (by decide)]
  decide +kernel
private theorem sq_3_59 : (upperAt logRows 10936248)^2<4*10896601*10^36 := by
  rw [←upperFast_eq (b:=10936248) validLogs (by decide)]
  decide +kernel
private theorem sq_3_60 : (upperAt logRows 10975968)^2<4*10936249*10^36 := by
  rw [←upperFast_eq (b:=10975968) validLogs (by decide)]
  decide +kernel
private theorem sq_3_61 : (upperAt logRows 11015760)^2<4*10975969*10^36 := by
  rw [←upperFast_eq (b:=11015760) validLogs (by decide)]
  decide +kernel
private theorem sq_3_62 : (upperAt logRows 11042328)^2<4*11015761*10^36 := by
  rw [←upperFast_eq (b:=11042328) validLogs (by decide)]
  decide +kernel
private theorem sq_3_63 : (upperAt logRows 11082240)^2<4*11042329*10^36 := by
  rw [←upperFast_eq (b:=11082240) validLogs (by decide)]
  decide +kernel
private theorem sq_3_64 : (upperAt logRows 11089566)^2<4*11082241*10^36 := by
  rw [←upperFast_eq (b:=11089566) validLogs (by decide)]
  decide +kernel
private theorem sq_3_65 : (upperAt logRows 11095560)^2<4*11089567*10^36 := by
  rw [←upperFast_eq (b:=11095560) validLogs (by decide)]
  decide +kernel
private theorem sq_3_66 : (upperAt logRows 11175648)^2<4*11095561*10^36 := by
  rw [←upperFast_eq (b:=11175648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_67 : (upperAt logRows 11202408)^2<4*11175649*10^36 := by
  rw [←upperFast_eq (b:=11202408) validLogs (by decide)]
  decide +kernel
private theorem sq_3_68 : (upperAt logRows 11282880)^2<4*11202409*10^36 := by
  rw [←upperFast_eq (b:=11282880) validLogs (by decide)]
  decide +kernel
private theorem sq_3_69 : (upperAt logRows 11296320)^2<4*11282881*10^36 := by
  rw [←upperFast_eq (b:=11296320) validLogs (by decide)]
  decide +kernel
private theorem sq_3_70 : (upperAt logRows 11363640)^2<4*11296321*10^36 := by
  rw [←upperFast_eq (b:=11363640) validLogs (by decide)]
  decide +kernel
private theorem sq_3_71 : (upperAt logRows 11377128)^2<4*11363641*10^36 := by
  rw [←upperFast_eq (b:=11377128) validLogs (by decide)]
  decide +kernel
private theorem sq_3_72 : (upperAt logRows 11485320)^2<4*11377129*10^36 := by
  rw [←upperFast_eq (b:=11485320) validLogs (by decide)]
  decide +kernel
private theorem sq_3_73 : (upperAt logRows 11498880)^2<4*11485321*10^36 := by
  rw [←upperFast_eq (b:=11498880) validLogs (by decide)]
  decide +kernel
private theorem sq_3_74 : (upperAt logRows 11607648)^2<4*11498881*10^36 := by
  rw [←upperFast_eq (b:=11607648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_75 : (upperAt logRows 11648568)^2<4*11607649*10^36 := by
  rw [←upperFast_eq (b:=11648568) validLogs (by decide)]
  decide +kernel
private theorem sq_3_76 : (upperAt logRows 11697082)^2<4*11648569*10^36 := by
  rw [←upperFast_eq (b:=11697082) validLogs (by decide)]
  decide +kernel
private theorem sq_3_77 : (upperAt logRows 11785488)^2<4*11697083*10^36 := by
  rw [←upperFast_eq (b:=11785488) validLogs (by decide)]
  decide +kernel
private theorem sq_3_78 : (upperAt logRows 11895600)^2<4*11785489*10^36 := by
  rw [←upperFast_eq (b:=11895600) validLogs (by decide)]
  decide +kernel
private theorem sq_3_79 : (upperAt logRows 11950848)^2<4*11895601*10^36 := by
  rw [←upperFast_eq (b:=11950848) validLogs (by decide)]
  decide +kernel
private theorem sq_3_80 : (upperAt logRows 11978520)^2<4*11950849*10^36 := by
  rw [←upperFast_eq (b:=11978520) validLogs (by decide)]
  decide +kernel
private theorem sq_3_81 : (upperAt logRows 11992368)^2<4*11978521*10^36 := by
  rw [←upperFast_eq (b:=11992368) validLogs (by decide)]
  decide +kernel
private theorem sq_3_82 : (upperAt logRows 12008988)^2<4*11992369*10^36 := by
  rw [←upperFast_eq (b:=12008988) validLogs (by decide)]
  decide +kernel
private theorem sq_3_83 : (upperAt logRows 12020088)^2<4*12008989*10^36 := by
  rw [←upperFast_eq (b:=12020088) validLogs (by decide)]
  decide +kernel
private theorem sq_3_84 : (upperAt logRows 12033960)^2<4*12020089*10^36 := by
  rw [←upperFast_eq (b:=12033960) validLogs (by decide)]
  decide +kernel
private theorem sq_3_85 : (upperAt logRows 12117360)^2<4*12033961*10^36 := by
  rw [←upperFast_eq (b:=12117360) validLogs (by decide)]
  decide +kernel
private theorem sq_3_86 : (upperAt logRows 12187080)^2<4*12117361*10^36 := by
  rw [←upperFast_eq (b:=12187080) validLogs (by decide)]
  decide +kernel
private theorem sq_3_87 : (upperAt logRows 12243000)^2<4*12187081*10^36 := by
  rw [←upperFast_eq (b:=12243000) validLogs (by decide)]
  decide +kernel
private theorem sq_3_88 : (upperAt logRows 12327120)^2<4*12243001*10^36 := by
  rw [←upperFast_eq (b:=12327120) validLogs (by decide)]
  decide +kernel
private theorem sq_3_89 : (upperAt logRows 12369288)^2<4*12327121*10^36 := by
  rw [←upperFast_eq (b:=12369288) validLogs (by decide)]
  decide +kernel
private theorem sq_3_90 : (upperAt logRows 12439728)^2<4*12369289*10^36 := by
  rw [←upperFast_eq (b:=12439728) validLogs (by decide)]
  decide +kernel
private theorem sq_3_91 : (upperAt logRows 12453840)^2<4*12439729*10^36 := by
  rw [←upperFast_eq (b:=12453840) validLogs (by decide)]
  decide +kernel
private theorem sq_3_92 : (upperAt logRows 12482088)^2<4*12453841*10^36 := by
  rw [←upperFast_eq (b:=12482088) validLogs (by decide)]
  decide +kernel
private theorem sq_3_93 : (upperAt logRows 12524520)^2<4*12482089*10^36 := by
  rw [←upperFast_eq (b:=12524520) validLogs (by decide)]
  decide +kernel
private theorem sq_3_94 : (upperAt logRows 12538680)^2<4*12524521*10^36 := by
  rw [←upperFast_eq (b:=12538680) validLogs (by decide)]
  decide +kernel
private theorem sq_3_95 : (upperAt logRows 12581208)^2<4*12538681*10^36 := by
  rw [←upperFast_eq (b:=12581208) validLogs (by decide)]
  decide +kernel
private theorem sq_3_96 : (upperAt logRows 12649336)^2<4*12581209*10^36 := by
  rw [←upperFast_eq (b:=12649336) validLogs (by decide)]
  decide +kernel
private theorem sq_3_97 : (upperAt logRows 12652248)^2<4*12649337*10^36 := by
  rw [←upperFast_eq (b:=12652248) validLogs (by decide)]
  decide +kernel
private theorem sq_3_98 : (upperAt logRows 12666480)^2<4*12652249*10^36 := by
  rw [←upperFast_eq (b:=12666480) validLogs (by decide)]
  decide +kernel
private theorem sq_3_99 : (upperAt logRows 12752040)^2<4*12666481*10^36 := by
  rw [←upperFast_eq (b:=12752040) validLogs (by decide)]
  decide +kernel
private theorem sq_3_100 : (upperAt logRows 12823560)^2<4*12752041*10^36 := by
  rw [←upperFast_eq (b:=12823560) validLogs (by decide)]
  decide +kernel
private theorem sq_3_101 : (upperAt logRows 12837888)^2<4*12823561*10^36 := by
  rw [←upperFast_eq (b:=12837888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_102 : (upperAt logRows 12909648)^2<4*12837889*10^36 := by
  rw [←upperFast_eq (b:=12909648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_103 : (upperAt logRows 13010448)^2<4*12909649*10^36 := by
  rw [←upperFast_eq (b:=13010448) validLogs (by decide)]
  decide +kernel
private theorem sq_3_104 : (upperAt logRows 13053768)^2<4*13010449*10^36 := by
  rw [←upperFast_eq (b:=13053768) validLogs (by decide)]
  decide +kernel
private theorem sq_3_105 : (upperAt logRows 13082688)^2<4*13053769*10^36 := by
  rw [←upperFast_eq (b:=13082688) validLogs (by decide)]
  decide +kernel
private theorem sq_3_106 : (upperAt logRows 13126128)^2<4*13082689*10^36 := by
  rw [←upperFast_eq (b:=13126128) validLogs (by decide)]
  decide +kernel
private theorem sq_3_107 : (upperAt logRows 13184160)^2<4*13126129*10^36 := by
  rw [←upperFast_eq (b:=13184160) validLogs (by decide)]
  decide +kernel
private theorem sq_3_108 : (upperAt logRows 13227768)^2<4*13184161*10^36 := by
  rw [←upperFast_eq (b:=13227768) validLogs (by decide)]
  decide +kernel
private theorem sq_3_109 : (upperAt logRows 13271448)^2<4*13227769*10^36 := by
  rw [←upperFast_eq (b:=13271448) validLogs (by decide)]
  decide +kernel
private theorem sq_3_110 : (upperAt logRows 13388280)^2<4*13271449*10^36 := by
  rw [←upperFast_eq (b:=13388280) validLogs (by decide)]
  decide +kernel
private theorem sq_3_111 : (upperAt logRows 13476240)^2<4*13388281*10^36 := by
  rw [←upperFast_eq (b:=13476240) validLogs (by decide)]
  decide +kernel
private theorem sq_3_112 : (upperAt logRows 13490928)^2<4*13476241*10^36 := by
  rw [←upperFast_eq (b:=13490928) validLogs (by decide)]
  decide +kernel
private theorem sq_3_113 : (upperAt logRows 13520328)^2<4*13490929*10^36 := by
  rw [←upperFast_eq (b:=13520328) validLogs (by decide)]
  decide +kernel
private theorem sq_3_114 : (upperAt logRows 13623480)^2<4*13520329*10^36 := by
  rw [←upperFast_eq (b:=13623480) validLogs (by decide)]
  decide +kernel
private theorem sq_3_115 : (upperAt logRows 13651918)^2<4*13623481*10^36 := by
  rw [←upperFast_eq (b:=13651918) validLogs (by decide)]
  decide +kernel
private theorem sq_3_116 : (upperAt logRows 13667808)^2<4*13651919*10^36 := by
  rw [←upperFast_eq (b:=13667808) validLogs (by decide)]
  decide +kernel
private theorem sq_3_117 : (upperAt logRows 13697400)^2<4*13667809*10^36 := by
  rw [←upperFast_eq (b:=13697400) validLogs (by decide)]
  decide +kernel
private theorem sq_3_118 : (upperAt logRows 13756680)^2<4*13697401*10^36 := by
  rw [←upperFast_eq (b:=13756680) validLogs (by decide)]
  decide +kernel
private theorem sq_3_119 : (upperAt logRows 13830960)^2<4*13756681*10^36 := by
  rw [←upperFast_eq (b:=13830960) validLogs (by decide)]
  decide +kernel
private theorem sq_3_120 : (upperAt logRows 13845840)^2<4*13830961*10^36 := by
  rw [←upperFast_eq (b:=13845840) validLogs (by decide)]
  decide +kernel
private theorem sq_3_121 : (upperAt logRows 13890528)^2<4*13845841*10^36 := by
  rw [←upperFast_eq (b:=13890528) validLogs (by decide)]
  decide +kernel
private theorem sq_3_122 : (upperAt logRows 13935288)^2<4*13890529*10^36 := by
  rw [←upperFast_eq (b:=13935288) validLogs (by decide)]
  decide +kernel
private theorem sq_3_123 : (upperAt logRows 13980120)^2<4*13935289*10^36 := by
  rw [←upperFast_eq (b:=13980120) validLogs (by decide)]
  decide +kernel
private theorem sq_3_124 : (upperAt logRows 13997520)^2<4*13980121*10^36 := by
  rw [←upperFast_eq (b:=13997520) validLogs (by decide)]
  decide +kernel
private theorem sq_3_125 : (upperAt logRows 14145120)^2<4*13997521*10^36 := by
  rw [←upperFast_eq (b:=14145120) validLogs (by decide)]
  decide +kernel
private theorem sq_3_126 : (upperAt logRows 14190288)^2<4*14145121*10^36 := by
  rw [←upperFast_eq (b:=14190288) validLogs (by decide)]
  decide +kernel
private theorem sq_3_127 : (upperAt logRows 14205360)^2<4*14190289*10^36 := by
  rw [←upperFast_eq (b:=14205360) validLogs (by decide)]
  decide +kernel
private theorem sq_3_128 : (upperAt logRows 14280840)^2<4*14205361*10^36 := by
  rw [←upperFast_eq (b:=14280840) validLogs (by decide)]
  decide +kernel
private theorem sq_3_129 : (upperAt logRows 14348906)^2<4*14280841*10^36 := by
  rw [←upperFast_eq (b:=14348906) validLogs (by decide)]
  decide +kernel
private theorem sq_3_130 : (upperAt logRows 14386848)^2<4*14348907*10^36 := by
  rw [←upperFast_eq (b:=14386848) validLogs (by decide)]
  decide +kernel
private theorem sq_3_131 : (upperAt logRows 14417208)^2<4*14386849*10^36 := by
  rw [←upperFast_eq (b:=14417208) validLogs (by decide)]
  decide +kernel
private theorem sq_3_132 : (upperAt logRows 14462808)^2<4*14417209*10^36 := by
  rw [←upperFast_eq (b:=14462808) validLogs (by decide)]
  decide +kernel
private theorem sq_3_133 : (upperAt logRows 14600040)^2<4*14462809*10^36 := by
  rw [←upperFast_eq (b:=14600040) validLogs (by decide)]
  decide +kernel
private theorem sq_3_134 : (upperAt logRows 14615328)^2<4*14600041*10^36 := by
  rw [←upperFast_eq (b:=14615328) validLogs (by decide)]
  decide +kernel
private theorem sq_3_135 : (upperAt logRows 14691888)^2<4*14615329*10^36 := by
  rw [←upperFast_eq (b:=14691888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_136 : (upperAt logRows 14799408)^2<4*14691889*10^36 := by
  rw [←upperFast_eq (b:=14799408) validLogs (by decide)]
  decide +kernel
private theorem sq_3_137 : (upperAt logRows 14830200)^2<4*14799409*10^36 := by
  rw [←upperFast_eq (b:=14830200) validLogs (by decide)]
  decide +kernel
private theorem sq_3_138 : (upperAt logRows 14845608)^2<4*14830201*10^36 := by
  rw [←upperFast_eq (b:=14845608) validLogs (by decide)]
  decide +kernel
private theorem sq_3_139 : (upperAt logRows 14922768)^2<4*14845609*10^36 := by
  rw [←upperFast_eq (b:=14922768) validLogs (by decide)]
  decide +kernel
private theorem sq_3_140 : (upperAt logRows 15031128)^2<4*14922769*10^36 := by
  rw [←upperFast_eq (b:=15031128) validLogs (by decide)]
  decide +kernel
private theorem sq_3_141 : (upperAt logRows 15062160)^2<4*15031129*10^36 := by
  rw [←upperFast_eq (b:=15062160) validLogs (by decide)]
  decide +kernel
private theorem sq_3_142 : (upperAt logRows 15124320)^2<4*15062161*10^36 := by
  rw [←upperFast_eq (b:=15124320) validLogs (by decide)]
  decide +kernel
private theorem sq_3_143 : (upperAt logRows 15264648)^2<4*15124321*10^36 := by
  rw [←upperFast_eq (b:=15264648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_144 : (upperAt logRows 15295920)^2<4*15264649*10^36 := by
  rw [←upperFast_eq (b:=15295920) validLogs (by decide)]
  decide +kernel
private theorem sq_3_145 : (upperAt logRows 15342888)^2<4*15295921*10^36 := by
  rw [←upperFast_eq (b:=15342888) validLogs (by decide)]
  decide +kernel
private theorem sq_3_146 : (upperAt logRows 15358560)^2<4*15342889*10^36 := by
  rw [←upperFast_eq (b:=15358560) validLogs (by decide)]
  decide +kernel
private theorem sq_3_147 : (upperAt logRows 15389928)^2<4*15358561*10^36 := by
  rw [←upperFast_eq (b:=15389928) validLogs (by decide)]
  decide +kernel
private theorem sq_3_148 : (upperAt logRows 15437040)^2<4*15389929*10^36 := by
  rw [←upperFast_eq (b:=15437040) validLogs (by decide)]
  decide +kernel
private theorem sq_3_149 : (upperAt logRows 15452760)^2<4*15437041*10^36 := by
  rw [←upperFast_eq (b:=15452760) validLogs (by decide)]
  decide +kernel
private theorem sq_3_150 : (upperAt logRows 15547248)^2<4*15452761*10^36 := by
  rw [←upperFast_eq (b:=15547248) validLogs (by decide)]
  decide +kernel
private theorem sq_3_151 : (upperAt logRows 15578808)^2<4*15547249*10^36 := by
  rw [←upperFast_eq (b:=15578808) validLogs (by decide)]
  decide +kernel
private theorem sq_3_152 : (upperAt logRows 15737088)^2<4*15578809*10^36 := by
  rw [←upperFast_eq (b:=15737088) validLogs (by decide)]
  decide +kernel
private theorem sq_3_153 : (upperAt logRows 15813250)^2<4*15737089*10^36 := by
  rw [←upperFast_eq (b:=15813250) validLogs (by decide)]
  decide +kernel
private theorem sq_3_154 : (upperAt logRows 15912120)^2<4*15813251*10^36 := by
  rw [←upperFast_eq (b:=15912120) validLogs (by decide)]
  decide +kernel
private theorem sq_3_155 : (upperAt logRows 16008000)^2<4*15912121*10^36 := by
  rw [←upperFast_eq (b:=16008000) validLogs (by decide)]
  decide +kernel
private theorem sq_3_156 : (upperAt logRows 16024008)^2<4*16008001*10^36 := by
  rw [←upperFast_eq (b:=16024008) validLogs (by decide)]
  decide +kernel
private theorem sq_3_157 : (upperAt logRows 16056048)^2<4*16024009*10^36 := by
  rw [←upperFast_eq (b:=16056048) validLogs (by decide)]
  decide +kernel
private theorem sq_3_158 : (upperAt logRows 16104168)^2<4*16056049*10^36 := by
  rw [←upperFast_eq (b:=16104168) validLogs (by decide)]
  decide +kernel
private theorem sq_3_159 : (upperAt logRows 16152360)^2<4*16104169*10^36 := by
  rw [←upperFast_eq (b:=16152360) validLogs (by decide)]
  decide +kernel
private theorem sq_3_160 : (upperAt logRows 16168440)^2<4*16152361*10^36 := by
  rw [←upperFast_eq (b:=16168440) validLogs (by decide)]
  decide +kernel
private theorem sq_3_161 : (upperAt logRows 16216728)^2<4*16168441*10^36 := by
  rw [←upperFast_eq (b:=16216728) validLogs (by decide)]
  decide +kernel
private theorem sq_3_162 : (upperAt logRows 16394400)^2<4*16216729*10^36 := by
  rw [←upperFast_eq (b:=16394400) validLogs (by decide)]
  decide +kernel
private theorem sq_3_163 : (upperAt logRows 16410600)^2<4*16394401*10^36 := by
  rw [←upperFast_eq (b:=16410600) validLogs (by decide)]
  decide +kernel
private theorem sq_3_164 : (upperAt logRows 16459248)^2<4*16410601*10^36 := by
  rw [←upperFast_eq (b:=16459248) validLogs (by decide)]
  decide +kernel
private theorem sq_3_165 : (upperAt logRows 16589328)^2<4*16459249*10^36 := by
  rw [←upperFast_eq (b:=16589328) validLogs (by decide)]
  decide +kernel
private theorem sq_3_166 : (upperAt logRows 16638240)^2<4*16589329*10^36 := by
  rw [←upperFast_eq (b:=16638240) validLogs (by decide)]
  decide +kernel
private theorem sq_3_167 : (upperAt logRows 16736280)^2<4*16638241*10^36 := by
  rw [←upperFast_eq (b:=16736280) validLogs (by decide)]
  decide +kernel
private theorem sq_3_168 : (upperAt logRows 16752648)^2<4*16736281*10^36 := by
  rw [←upperFast_eq (b:=16752648) validLogs (by decide)]
  decide +kernel
private theorem sq_3_169 : (upperAt logRows 16777215)^2<4*16752649*10^36 := by
  rw [←upperFast_eq (b:=16777215) validLogs (by decide)]
  decide +kernel
private theorem sq_3_170 : (upperAt logRows 16777216)^2<4*16777216*10^36 := by
  rw [←upperFast_eq (b:=16777216) validLogs (by decide)]
  decide +kernel
theorem checkedCells_3 : CellsValid logRows 7880599 cells_3 := by
  refine ⟨rfl,by decide,sq_3_0,?_⟩
  refine ⟨rfl,by decide,sq_3_1,?_⟩
  refine ⟨rfl,by decide,sq_3_2,?_⟩
  refine ⟨rfl,by decide,sq_3_3,?_⟩
  refine ⟨rfl,by decide,sq_3_4,?_⟩
  refine ⟨rfl,by decide,sq_3_5,?_⟩
  refine ⟨rfl,by decide,sq_3_6,?_⟩
  refine ⟨rfl,by decide,sq_3_7,?_⟩
  refine ⟨rfl,by decide,sq_3_8,?_⟩
  refine ⟨rfl,by decide,sq_3_9,?_⟩
  refine ⟨rfl,by decide,sq_3_10,?_⟩
  refine ⟨rfl,by decide,sq_3_11,?_⟩
  refine ⟨rfl,by decide,sq_3_12,?_⟩
  refine ⟨rfl,by decide,sq_3_13,?_⟩
  refine ⟨rfl,by decide,sq_3_14,?_⟩
  refine ⟨rfl,by decide,sq_3_15,?_⟩
  refine ⟨rfl,by decide,sq_3_16,?_⟩
  refine ⟨rfl,by decide,sq_3_17,?_⟩
  refine ⟨rfl,by decide,sq_3_18,?_⟩
  refine ⟨rfl,by decide,sq_3_19,?_⟩
  refine ⟨rfl,by decide,sq_3_20,?_⟩
  refine ⟨rfl,by decide,sq_3_21,?_⟩
  refine ⟨rfl,by decide,sq_3_22,?_⟩
  refine ⟨rfl,by decide,sq_3_23,?_⟩
  refine ⟨rfl,by decide,sq_3_24,?_⟩
  refine ⟨rfl,by decide,sq_3_25,?_⟩
  refine ⟨rfl,by decide,sq_3_26,?_⟩
  refine ⟨rfl,by decide,sq_3_27,?_⟩
  refine ⟨rfl,by decide,sq_3_28,?_⟩
  refine ⟨rfl,by decide,sq_3_29,?_⟩
  refine ⟨rfl,by decide,sq_3_30,?_⟩
  refine ⟨rfl,by decide,sq_3_31,?_⟩
  refine ⟨rfl,by decide,sq_3_32,?_⟩
  refine ⟨rfl,by decide,sq_3_33,?_⟩
  refine ⟨rfl,by decide,sq_3_34,?_⟩
  refine ⟨rfl,by decide,sq_3_35,?_⟩
  refine ⟨rfl,by decide,sq_3_36,?_⟩
  refine ⟨rfl,by decide,sq_3_37,?_⟩
  refine ⟨rfl,by decide,sq_3_38,?_⟩
  refine ⟨rfl,by decide,sq_3_39,?_⟩
  refine ⟨rfl,by decide,sq_3_40,?_⟩
  refine ⟨rfl,by decide,sq_3_41,?_⟩
  refine ⟨rfl,by decide,sq_3_42,?_⟩
  refine ⟨rfl,by decide,sq_3_43,?_⟩
  refine ⟨rfl,by decide,sq_3_44,?_⟩
  refine ⟨rfl,by decide,sq_3_45,?_⟩
  refine ⟨rfl,by decide,sq_3_46,?_⟩
  refine ⟨rfl,by decide,sq_3_47,?_⟩
  refine ⟨rfl,by decide,sq_3_48,?_⟩
  refine ⟨rfl,by decide,sq_3_49,?_⟩
  refine ⟨rfl,by decide,sq_3_50,?_⟩
  refine ⟨rfl,by decide,sq_3_51,?_⟩
  refine ⟨rfl,by decide,sq_3_52,?_⟩
  refine ⟨rfl,by decide,sq_3_53,?_⟩
  refine ⟨rfl,by decide,sq_3_54,?_⟩
  refine ⟨rfl,by decide,sq_3_55,?_⟩
  refine ⟨rfl,by decide,sq_3_56,?_⟩
  refine ⟨rfl,by decide,sq_3_57,?_⟩
  refine ⟨rfl,by decide,sq_3_58,?_⟩
  refine ⟨rfl,by decide,sq_3_59,?_⟩
  refine ⟨rfl,by decide,sq_3_60,?_⟩
  refine ⟨rfl,by decide,sq_3_61,?_⟩
  refine ⟨rfl,by decide,sq_3_62,?_⟩
  refine ⟨rfl,by decide,sq_3_63,?_⟩
  refine ⟨rfl,by decide,sq_3_64,?_⟩
  refine ⟨rfl,by decide,sq_3_65,?_⟩
  refine ⟨rfl,by decide,sq_3_66,?_⟩
  refine ⟨rfl,by decide,sq_3_67,?_⟩
  refine ⟨rfl,by decide,sq_3_68,?_⟩
  refine ⟨rfl,by decide,sq_3_69,?_⟩
  refine ⟨rfl,by decide,sq_3_70,?_⟩
  refine ⟨rfl,by decide,sq_3_71,?_⟩
  refine ⟨rfl,by decide,sq_3_72,?_⟩
  refine ⟨rfl,by decide,sq_3_73,?_⟩
  refine ⟨rfl,by decide,sq_3_74,?_⟩
  refine ⟨rfl,by decide,sq_3_75,?_⟩
  refine ⟨rfl,by decide,sq_3_76,?_⟩
  refine ⟨rfl,by decide,sq_3_77,?_⟩
  refine ⟨rfl,by decide,sq_3_78,?_⟩
  refine ⟨rfl,by decide,sq_3_79,?_⟩
  refine ⟨rfl,by decide,sq_3_80,?_⟩
  refine ⟨rfl,by decide,sq_3_81,?_⟩
  refine ⟨rfl,by decide,sq_3_82,?_⟩
  refine ⟨rfl,by decide,sq_3_83,?_⟩
  refine ⟨rfl,by decide,sq_3_84,?_⟩
  refine ⟨rfl,by decide,sq_3_85,?_⟩
  refine ⟨rfl,by decide,sq_3_86,?_⟩
  refine ⟨rfl,by decide,sq_3_87,?_⟩
  refine ⟨rfl,by decide,sq_3_88,?_⟩
  refine ⟨rfl,by decide,sq_3_89,?_⟩
  refine ⟨rfl,by decide,sq_3_90,?_⟩
  refine ⟨rfl,by decide,sq_3_91,?_⟩
  refine ⟨rfl,by decide,sq_3_92,?_⟩
  refine ⟨rfl,by decide,sq_3_93,?_⟩
  refine ⟨rfl,by decide,sq_3_94,?_⟩
  refine ⟨rfl,by decide,sq_3_95,?_⟩
  refine ⟨rfl,by decide,sq_3_96,?_⟩
  refine ⟨rfl,by decide,sq_3_97,?_⟩
  refine ⟨rfl,by decide,sq_3_98,?_⟩
  refine ⟨rfl,by decide,sq_3_99,?_⟩
  refine ⟨rfl,by decide,sq_3_100,?_⟩
  refine ⟨rfl,by decide,sq_3_101,?_⟩
  refine ⟨rfl,by decide,sq_3_102,?_⟩
  refine ⟨rfl,by decide,sq_3_103,?_⟩
  refine ⟨rfl,by decide,sq_3_104,?_⟩
  refine ⟨rfl,by decide,sq_3_105,?_⟩
  refine ⟨rfl,by decide,sq_3_106,?_⟩
  refine ⟨rfl,by decide,sq_3_107,?_⟩
  refine ⟨rfl,by decide,sq_3_108,?_⟩
  refine ⟨rfl,by decide,sq_3_109,?_⟩
  refine ⟨rfl,by decide,sq_3_110,?_⟩
  refine ⟨rfl,by decide,sq_3_111,?_⟩
  refine ⟨rfl,by decide,sq_3_112,?_⟩
  refine ⟨rfl,by decide,sq_3_113,?_⟩
  refine ⟨rfl,by decide,sq_3_114,?_⟩
  refine ⟨rfl,by decide,sq_3_115,?_⟩
  refine ⟨rfl,by decide,sq_3_116,?_⟩
  refine ⟨rfl,by decide,sq_3_117,?_⟩
  refine ⟨rfl,by decide,sq_3_118,?_⟩
  refine ⟨rfl,by decide,sq_3_119,?_⟩
  refine ⟨rfl,by decide,sq_3_120,?_⟩
  refine ⟨rfl,by decide,sq_3_121,?_⟩
  refine ⟨rfl,by decide,sq_3_122,?_⟩
  refine ⟨rfl,by decide,sq_3_123,?_⟩
  refine ⟨rfl,by decide,sq_3_124,?_⟩
  refine ⟨rfl,by decide,sq_3_125,?_⟩
  refine ⟨rfl,by decide,sq_3_126,?_⟩
  refine ⟨rfl,by decide,sq_3_127,?_⟩
  refine ⟨rfl,by decide,sq_3_128,?_⟩
  refine ⟨rfl,by decide,sq_3_129,?_⟩
  refine ⟨rfl,by decide,sq_3_130,?_⟩
  refine ⟨rfl,by decide,sq_3_131,?_⟩
  refine ⟨rfl,by decide,sq_3_132,?_⟩
  refine ⟨rfl,by decide,sq_3_133,?_⟩
  refine ⟨rfl,by decide,sq_3_134,?_⟩
  refine ⟨rfl,by decide,sq_3_135,?_⟩
  refine ⟨rfl,by decide,sq_3_136,?_⟩
  refine ⟨rfl,by decide,sq_3_137,?_⟩
  refine ⟨rfl,by decide,sq_3_138,?_⟩
  refine ⟨rfl,by decide,sq_3_139,?_⟩
  refine ⟨rfl,by decide,sq_3_140,?_⟩
  refine ⟨rfl,by decide,sq_3_141,?_⟩
  refine ⟨rfl,by decide,sq_3_142,?_⟩
  refine ⟨rfl,by decide,sq_3_143,?_⟩
  refine ⟨rfl,by decide,sq_3_144,?_⟩
  refine ⟨rfl,by decide,sq_3_145,?_⟩
  refine ⟨rfl,by decide,sq_3_146,?_⟩
  refine ⟨rfl,by decide,sq_3_147,?_⟩
  refine ⟨rfl,by decide,sq_3_148,?_⟩
  refine ⟨rfl,by decide,sq_3_149,?_⟩
  refine ⟨rfl,by decide,sq_3_150,?_⟩
  refine ⟨rfl,by decide,sq_3_151,?_⟩
  refine ⟨rfl,by decide,sq_3_152,?_⟩
  refine ⟨rfl,by decide,sq_3_153,?_⟩
  refine ⟨rfl,by decide,sq_3_154,?_⟩
  refine ⟨rfl,by decide,sq_3_155,?_⟩
  refine ⟨rfl,by decide,sq_3_156,?_⟩
  refine ⟨rfl,by decide,sq_3_157,?_⟩
  refine ⟨rfl,by decide,sq_3_158,?_⟩
  refine ⟨rfl,by decide,sq_3_159,?_⟩
  refine ⟨rfl,by decide,sq_3_160,?_⟩
  refine ⟨rfl,by decide,sq_3_161,?_⟩
  refine ⟨rfl,by decide,sq_3_162,?_⟩
  refine ⟨rfl,by decide,sq_3_163,?_⟩
  refine ⟨rfl,by decide,sq_3_164,?_⟩
  refine ⟨rfl,by decide,sq_3_165,?_⟩
  refine ⟨rfl,by decide,sq_3_166,?_⟩
  refine ⟨rfl,by decide,sq_3_167,?_⟩
  refine ⟨rfl,by decide,sq_3_168,?_⟩
  refine ⟨rfl,by decide,sq_3_169,?_⟩
  refine ⟨rfl,by decide,sq_3_170,?_⟩
  trivial
theorem endCells_3 : cellsEnd 7880599 cells_3=16777217 := by decide +kernel
end JacobsthalFormal.V8Transfer.PrimeGap
