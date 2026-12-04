import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row138 : strongRow 138=true := by
  have h0 : sum 138 0=0 := rfl
  have h25 : sum 138 25=115522107579099 := sum_step h0 (by decide +kernel : part 138 0 25=115522107579099)
  have h50 : sum 138 50=214883342578924 := sum_step h25 (by decide +kernel : part 138 25 25=99361234999825)
  have h75 : sum 138 75=292393011526851 := sum_step h50 (by decide +kernel : part 138 50 25=77509668947927)
  have h100 : sum 138 100=346835160498641 := sum_step h75 (by decide +kernel : part 138 75 25=54442148971790)
  have h125 : sum 138 125=380611215799264 := sum_step h100 (by decide +kernel : part 138 100 25=33776055300623)
  have h150 : sum 138 150=398577164195594 := sum_step h125 (by decide +kernel : part 138 125 25=17965948396330)
  have h175 : sum 138 175=406189495324999 := sum_step h150 (by decide +kernel : part 138 150 25=7612331129405)
  have h200 : sum 138 200=408363564801576 := sum_step h175 (by decide +kernel : part 138 175 25=2174069476577)
  have h225 : sum 138 225=408597221320030 := sum_step h200 (by decide +kernel : part 138 200 25=233656518454)
  have h250 : sum 138 250=408954076253248 := sum_step h225 (by decide +kernel : part 138 225 25=356854933218)
  have h275 : sum 138 275=409980205644763 := sum_step h250 (by decide +kernel : part 138 250 25=1026129391515)
  have h300 : sum 138 300=411338906915050 := sum_step h275 (by decide +kernel : part 138 275 25=1358701270287)
  have h325 : sum 138 325=412528178612304 := sum_step h300 (by decide +kernel : part 138 300 25=1189271697254)
  have h350 : sum 138 350=413249465810655 := sum_step h325 (by decide +kernel : part 138 325 25=721287198351)
  have h375 : sum 138 375=413519782496616 := sum_step h350 (by decide +kernel : part 138 350 25=270316685961)
  have h400 : sum 138 400=413555335489950 := sum_step h375 (by decide +kernel : part 138 375 25=35552993334)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row139 : strongRow 139=true := by
  have h0 : sum 139 0=0 := rfl
  have h25 : sum 139 25=116056597340376 := sum_step h0 (by decide +kernel : part 139 0 25=116056597340376)
  have h50 : sum 139 50=215837250462976 := sum_step h25 (by decide +kernel : part 139 25 25=99780653122600)
  have h75 : sum 139 75=293551272403722 := sum_step h50 (by decide +kernel : part 139 50 25=77714021940746)
  have h100 : sum 139 100=348091131705449 := sum_step h75 (by decide +kernel : part 139 75 25=54539859301727)
  have h125 : sum 139 125=381870536734305 := sum_step h100 (by decide +kernel : part 139 100 25=33779405028856)
  have h150 : sum 139 150=399705257610641 := sum_step h125 (by decide +kernel : part 139 125 25=17834720876336)
  have h175 : sum 139 175=407224023593214 := sum_step h150 (by decide +kernel : part 139 150 25=7518765982573)
  have h200 : sum 139 200=409349768335390 := sum_step h175 (by decide +kernel : part 139 175 25=2125744742176)
  have h225 : sum 139 225=409566110013421 := sum_step h200 (by decide +kernel : part 139 200 25=216341678031)
  have h250 : sum 139 250=409947385977534 := sum_step h225 (by decide +kernel : part 139 225 25=381275964113)
  have h275 : sum 139 275=411004734433046 := sum_step h250 (by decide +kernel : part 139 250 25=1057348455512)
  have h300 : sum 139 300=412392141296629 := sum_step h275 (by decide +kernel : part 139 275 25=1387406863583)
  have h325 : sum 139 325=413596029642056 := sum_step h300 (by decide +kernel : part 139 300 25=1203888345427)
  have h350 : sum 139 350=414320760881457 := sum_step h325 (by decide +kernel : part 139 325 25=724731239401)
  have h375 : sum 139 375=414590478417058 := sum_step h350 (by decide +kernel : part 139 350 25=269717535601)
  have h400 : sum 139 400=414625677672199 := sum_step h375 (by decide +kernel : part 139 375 25=35199255141)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row140 : strongRow 140=true := by
  have h0 : sum 140 0=0 := rfl
  have h25 : sum 140 25=116541670513332 := sum_step h0 (by decide +kernel : part 140 0 25=116541670513332)
  have h50 : sum 140 50=216661894768758 := sum_step h25 (by decide +kernel : part 140 25 25=100120224255426)
  have h75 : sum 140 75=294579187049553 := sum_step h50 (by decide +kernel : part 140 50 25=77917292280795)
  have h100 : sum 140 100=349070472228832 := sum_step h75 (by decide +kernel : part 140 75 25=54491285179279)
  have h125 : sum 140 125=382709457459862 := sum_step h100 (by decide +kernel : part 140 100 25=33638985231030)
  have h150 : sum 140 150=400412211564856 := sum_step h125 (by decide +kernel : part 140 125 25=17702754104994)
  have h175 : sum 140 175=407800949583494 := sum_step h150 (by decide +kernel : part 140 150 25=7388738018638)
  have h200 : sum 140 200=409844004023160 := sum_step h175 (by decide +kernel : part 140 175 25=2043054439666)
  have h225 : sum 140 225=410043889405767 := sum_step h200 (by decide +kernel : part 140 200 25=199885382607)
  have h250 : sum 140 250=410454633657961 := sum_step h225 (by decide +kernel : part 140 225 25=410744252194)
  have h275 : sum 140 275=411555230829018 := sum_step h250 (by decide +kernel : part 140 250 25=1100597171057)
  have h300 : sum 140 300=412973665158059 := sum_step h275 (by decide +kernel : part 140 275 25=1418434329041)
  have h325 : sum 140 325=414192245713103 := sum_step h300 (by decide +kernel : part 140 300 25=1218580555044)
  have h350 : sum 140 350=414920995047382 := sum_step h325 (by decide +kernel : part 140 325 25=728749334279)
  have h375 : sum 140 375=415189969725295 := sum_step h350 (by decide +kernel : part 140 350 25=268974677913)
  have h400 : sum 140 400=415224802260430 := sum_step h375 (by decide +kernel : part 140 375 25=34832535135)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row141 : strongRow 141=true := by
  have h0 : sum 141 0=0 := rfl
  have h25 : sum 141 25=117078476601239 := sum_step h0 (by decide +kernel : part 141 0 25=117078476601239)
  have h50 : sum 141 50=217676284216948 := sum_step h25 (by decide +kernel : part 141 25 25=100597807615709)
  have h75 : sum 141 75=295982178535601 := sum_step h50 (by decide +kernel : part 141 50 25=78305894318653)
  have h100 : sum 141 100=350607732652298 := sum_step h75 (by decide +kernel : part 141 75 25=54625554116697)
  have h125 : sum 141 125=384271876665493 := sum_step h100 (by decide +kernel : part 141 100 25=33664144013195)
  have h150 : sum 141 150=401965100209678 := sum_step h125 (by decide +kernel : part 141 125 25=17693223544185)
  have h175 : sum 141 175=409296143517813 := sum_step h150 (by decide +kernel : part 141 150 25=7331043308135)
  have h200 : sum 141 200=411292046303068 := sum_step h175 (by decide +kernel : part 141 175 25=1995902785255)
  have h225 : sum 141 225=411482893048261 := sum_step h200 (by decide +kernel : part 141 200 25=190846745193)
  have h250 : sum 141 250=411914523168307 := sum_step h225 (by decide +kernel : part 141 225 25=431630120046)
  have h275 : sum 141 275=413047090882153 := sum_step h250 (by decide +kernel : part 141 250 25=1132567713846)
  have h300 : sum 141 300=414488359611353 := sum_step h275 (by decide +kernel : part 141 275 25=1441268729200)
  have h325 : sum 141 325=415717862264158 := sum_step h300 (by decide +kernel : part 141 300 25=1229502652805)
  have h350 : sum 141 350=416449625822438 := sum_step h325 (by decide +kernel : part 141 325 25=731763558280)
  have h375 : sum 141 375=416717938400315 := sum_step h350 (by decide +kernel : part 141 350 25=268312577877)
  have h400 : sum 141 400=416752469229241 := sum_step h375 (by decide +kernel : part 141 375 25=34530828926)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row142 : strongRow 142=true := by
  have h0 : sum 142 0=0 := rfl
  have h25 : sum 142 25=117616507693762 := sum_step h0 (by decide +kernel : part 142 0 25=117616507693762)
  have h50 : sum 142 50=218629139407494 := sum_step h25 (by decide +kernel : part 142 25 25=101012631713732)
  have h75 : sum 142 75=297137437989969 := sum_step h50 (by decide +kernel : part 142 50 25=78508298582475)
  have h100 : sum 142 100=351857177293844 := sum_step h75 (by decide +kernel : part 142 75 25=54719739303875)
  have h125 : sum 142 125=385515322570140 := sum_step h100 (by decide +kernel : part 142 100 25=33658145276296)
  have h150 : sum 142 150=403075101868783 := sum_step h125 (by decide +kernel : part 142 125 25=17559779298643)
  have h175 : sum 142 175=410312845771331 := sum_step h150 (by decide +kernel : part 142 150 25=7237743902548)
  have h200 : sum 142 200=412262006664546 := sum_step h175 (by decide +kernel : part 142 175 25=1949160893215)
  have h225 : sum 142 225=412439067793412 := sum_step h200 (by decide +kernel : part 142 200 25=177061128866)
  have h250 : sum 142 250=412897557249600 := sum_step h225 (by decide +kernel : part 142 225 25=458489456188)
  have h275 : sum 142 275=414062405123547 := sum_step h250 (by decide +kernel : part 142 250 25=1164847873947)
  have h300 : sum 142 300=415532578316195 := sum_step h275 (by decide +kernel : part 142 275 25=1470173192648)
  have h325 : sum 142 325=416775963887885 := sum_step h300 (by decide +kernel : part 142 300 25=1243385571690)
  have h350 : sum 142 350=417510546795428 := sum_step h325 (by decide +kernel : part 142 325 25=734582907543)
  have h375 : sum 142 375=417777977348509 := sum_step h350 (by decide +kernel : part 142 350 25=267430553081)
  have h400 : sum 142 400=417812118473726 := sum_step h375 (by decide +kernel : part 142 375 25=34141125217)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row143 : strongRow 143=true := by
  have h0 : sum 143 0=0 := rfl
  have h25 : sum 143 25=118155776503022 := sum_step h0 (by decide +kernel : part 143 0 25=118155776503022)
  have h50 : sum 143 50=219580544571490 := sum_step h25 (by decide +kernel : part 143 25 25=101424768068468)
  have h75 : sum 143 75=298318223977884 := sum_step h50 (by decide +kernel : part 143 50 25=78737679406394)
  have h100 : sum 143 100=353131121056628 := sum_step h75 (by decide +kernel : part 143 75 25=54812897078744)
  have h125 : sum 143 125=386725602476310 := sum_step h100 (by decide +kernel : part 143 100 25=33594481419682)
  have h150 : sum 143 150=404201342039836 := sum_step h125 (by decide +kernel : part 143 125 25=17475739563526)
  have h175 : sum 143 175=411345858605393 := sum_step h150 (by decide +kernel : part 143 150 25=7144516565557)
  have h200 : sum 143 200=413235674096206 := sum_step h175 (by decide +kernel : part 143 175 25=1889815490813)
  have h225 : sum 143 225=413406435372897 := sum_step h200 (by decide +kernel : part 143 200 25=170761276691)
  have h250 : sum 143 250=413892626499983 := sum_step h225 (by decide +kernel : part 143 225 25=486191127086)
  have h275 : sum 143 275=415093609286038 := sum_step h250 (by decide +kernel : part 143 250 25=1200982786055)
  have h300 : sum 143 300=416590014094214 := sum_step h275 (by decide +kernel : part 143 275 25=1496404808176)
  have h325 : sum 143 325=417847012822903 := sum_step h300 (by decide +kernel : part 143 300 25=1256998728689)
  have h350 : sum 143 350=418584208159148 := sum_step h325 (by decide +kernel : part 143 325 25=737195336245)
  have h375 : sum 143 375=418850735774014 := sum_step h350 (by decide +kernel : part 143 350 25=266527614866)
  have h400 : sum 143 400=418884475276699 := sum_step h375 (by decide +kernel : part 143 375 25=33739502685)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows138 : rows 138 6=true := by
  change ((((((true && strongRow 138) && strongRow 139) && strongRow 140) && strongRow 141) && strongRow 142) && strongRow 143) = true
  simp only [row138,row139,row140,row141,row142,row143,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
