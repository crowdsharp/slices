import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row72 : strongRow 72=true := by
  have h0 : sum 72 0=0 := rfl
  have h25 : sum 72 25=83415976876986 := sum_step h0 (by decide +kernel : part 72 0 25=83415976876986)
  have h50 : sum 72 50=156745322548216 := sum_step h25 (by decide +kernel : part 72 25 25=73329345671230)
  have h75 : sum 72 75=217234652804214 := sum_step h50 (by decide +kernel : part 72 50 25=60489330255998)
  have h100 : sum 72 100=263927777790218 := sum_step h75 (by decide +kernel : part 72 75 25=46693124986004)
  have h125 : sum 72 125=297448155824880 := sum_step h100 (by decide +kernel : part 72 100 25=33520378034662)
  have h150 : sum 72 150=319600356876687 := sum_step h125 (by decide +kernel : part 72 125 25=22152201051807)
  have h175 : sum 72 175=332838025951512 := sum_step h150 (by decide +kernel : part 72 150 25=13237669074825)
  have h200 : sum 72 200=339776814520169 := sum_step h175 (by decide +kernel : part 72 175 25=6938788568657)
  have h225 : sum 72 225=342792831945174 := sum_step h200 (by decide +kernel : part 72 200 25=3016017425005)
  have h250 : sum 72 250=343755900606471 := sum_step h225 (by decide +kernel : part 72 225 25=963068661297)
  have h275 : sum 72 275=343912457353009 := sum_step h250 (by decide +kernel : part 72 250 25=156556746538)
  have h300 : sum 72 300=343951715982398 := sum_step h275 (by decide +kernel : part 72 275 25=39258629389)
  have h325 : sum 72 325=344110829616238 := sum_step h300 (by decide +kernel : part 72 300 25=159113633840)
  have h350 : sum 72 350=344314713017349 := sum_step h325 (by decide +kernel : part 72 325 25=203883401111)
  have h375 : sum 72 375=344444462086111 := sum_step h350 (by decide +kernel : part 72 350 25=129749068762)
  have h400 : sum 72 400=344470825936609 := sum_step h375 (by decide +kernel : part 72 375 25=26363850498)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row73 : strongRow 73=true := by
  have h0 : sum 73 0=0 := rfl
  have h25 : sum 73 25=83867838285566 := sum_step h0 (by decide +kernel : part 73 0 25=83867838285566)
  have h50 : sum 73 50=157576443352126 := sum_step h25 (by decide +kernel : part 73 25 25=73708605066560)
  have h75 : sum 73 75=218329558750354 := sum_step h50 (by decide +kernel : part 73 50 25=60753115398228)
  have h100 : sum 73 100=265171997004173 := sum_step h75 (by decide +kernel : part 73 75 25=46842438253819)
  have h125 : sum 73 125=298742264815966 := sum_step h100 (by decide +kernel : part 73 100 25=33570267811793)
  have h150 : sum 73 150=320869658271306 := sum_step h125 (by decide +kernel : part 73 125 25=22127393455340)
  have h175 : sum 73 175=334039470056237 := sum_step h150 (by decide +kernel : part 73 150 25=13169811784931)
  have h200 : sum 73 200=340904199094189 := sum_step h175 (by decide +kernel : part 73 175 25=6864729037952)
  have h225 : sum 73 225=343864297581725 := sum_step h200 (by decide +kernel : part 73 200 25=2960098487536)
  have h250 : sum 73 250=344791632679169 := sum_step h225 (by decide +kernel : part 73 225 25=927335097444)
  have h275 : sum 73 275=344935119163397 := sum_step h250 (by decide +kernel : part 73 250 25=143486484228)
  have h300 : sum 73 300=344979731334893 := sum_step h275 (by decide +kernel : part 73 275 25=44612171496)
  have h325 : sum 73 325=345149518079562 := sum_step h300 (by decide +kernel : part 73 300 25=169786744669)
  have h350 : sum 73 350=345361684111167 := sum_step h325 (by decide +kernel : part 73 325 25=212166031605)
  have h375 : sum 73 375=345495104211777 := sum_step h350 (by decide +kernel : part 73 350 25=133420100610)
  have h400 : sum 73 400=345521992517954 := sum_step h375 (by decide +kernel : part 73 375 25=26888306177)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row74 : strongRow 74=true := by
  have h0 : sum 74 0=0 := rfl
  have h25 : sum 74 25=84316119708781 := sum_step h0 (by decide +kernel : part 74 0 25=84316119708781)
  have h50 : sum 74 50=158398044489707 := sum_step h25 (by decide +kernel : part 74 25 25=74081924780926)
  have h75 : sum 74 75=219423391945224 := sum_step h50 (by decide +kernel : part 74 50 25=61025347455517)
  have h100 : sum 74 100=266409331262012 := sum_step h75 (by decide +kernel : part 74 75 25=46985939316788)
  have h125 : sum 74 125=300023672190222 := sum_step h100 (by decide +kernel : part 74 100 25=33614340928210)
  have h150 : sum 74 150=322120740209303 := sum_step h125 (by decide +kernel : part 74 125 25=22097068019081)
  have h175 : sum 74 175=335222284668588 := sum_step h150 (by decide +kernel : part 74 150 25=13101544459285)
  have h200 : sum 74 200=342015875168359 := sum_step h175 (by decide +kernel : part 74 175 25=6793590499771)
  have h225 : sum 74 225=344913945406752 := sum_step h200 (by decide +kernel : part 74 200 25=2898070238393)
  have h250 : sum 74 250=345806346865447 := sum_step h225 (by decide +kernel : part 74 225 25=892401458695)
  have h275 : sum 74 275=345937345584177 := sum_step h250 (by decide +kernel : part 74 250 25=130998718730)
  have h300 : sum 74 300=345988095242363 := sum_step h275 (by decide +kernel : part 74 275 25=50749658186)
  have h325 : sum 74 325=346168862251929 := sum_step h300 (by decide +kernel : part 74 300 25=180767009566)
  have h350 : sum 74 350=346389595314629 := sum_step h325 (by decide +kernel : part 74 325 25=220733062700)
  have h375 : sum 74 375=346526680466294 := sum_step h350 (by decide +kernel : part 74 350 25=137085151665)
  have h400 : sum 74 400=346554086304810 := sum_step h375 (by decide +kernel : part 74 375 25=27405838516)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row75 : strongRow 75=true := by
  have h0 : sum 75 0=0 := rfl
  have h25 : sum 75 25=84767102959976 := sum_step h0 (by decide +kernel : part 75 0 25=84767102959976)
  have h50 : sum 75 50=159224659869151 := sum_step h25 (by decide +kernel : part 75 25 25=74457556909175)
  have h75 : sum 75 75=220513390322347 := sum_step h50 (by decide +kernel : part 75 50 25=61288730453196)
  have h100 : sum 75 100=267641899420156 := sum_step h75 (by decide +kernel : part 75 75 25=47128509097809)
  have h125 : sum 75 125=301299023561189 := sum_step h100 (by decide +kernel : part 75 100 25=33657124141033)
  have h150 : sum 75 150=323364573385637 := sum_step h125 (by decide +kernel : part 75 125 25=22065549824448)
  have h175 : sum 75 175=336396482455250 := sum_step h150 (by decide +kernel : part 75 150 25=13031909069613)
  have h200 : sum 75 200=343112435959444 := sum_step h175 (by decide +kernel : part 75 175 25=6715953504194)
  have h225 : sum 75 225=345952244695092 := sum_step h200 (by decide +kernel : part 75 200 25=2839808735648)
  have h250 : sum 75 250=346810017616931 := sum_step h225 (by decide +kernel : part 75 225 25=857772921839)
  have h275 : sum 75 275=346928822171543 := sum_step h250 (by decide +kernel : part 75 250 25=118804554612)
  have h300 : sum 75 300=346986497599730 := sum_step h275 (by decide +kernel : part 75 275 25=57675428187)
  have h325 : sum 75 325=347178682358026 := sum_step h300 (by decide +kernel : part 75 300 25=192184758296)
  have h350 : sum 75 350=347408063212171 := sum_step h325 (by decide +kernel : part 75 325 25=229380854145)
  have h375 : sum 75 375=347548801836060 := sum_step h350 (by decide +kernel : part 75 350 25=140738623889)
  have h400 : sum 75 400=347576733747400 := sum_step h375 (by decide +kernel : part 75 375 25=27931911340)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row76 : strongRow 76=true := by
  have h0 : sum 76 0=0 := rfl
  have h25 : sum 76 25=85218736948652 := sum_step h0 (by decide +kernel : part 76 0 25=85218736948652)
  have h50 : sum 76 50=160050372480772 := sum_step h25 (by decide +kernel : part 76 25 25=74831635532120)
  have h75 : sum 76 75=221593449682669 := sum_step h50 (by decide +kernel : part 76 50 25=61543077201897)
  have h100 : sum 76 100=268863629576217 := sum_step h75 (by decide +kernel : part 76 75 25=47270179893548)
  have h125 : sum 76 125=302552201167442 := sum_step h100 (by decide +kernel : part 76 100 25=33688571591225)
  have h150 : sum 76 150=324576683277440 := sum_step h125 (by decide +kernel : part 76 125 25=22024482109998)
  have h175 : sum 76 175=337535002774481 := sum_step h150 (by decide +kernel : part 76 150 25=12958319497041)
  have h200 : sum 76 200=344172682065705 := sum_step h175 (by decide +kernel : part 76 175 25=6637679291224)
  have h225 : sum 76 225=346951160210496 := sum_step h200 (by decide +kernel : part 76 200 25=2778478144791)
  have h250 : sum 76 250=347773702883181 := sum_step h225 (by decide +kernel : part 76 225 25=822542672685)
  have h275 : sum 76 275=347880948877747 := sum_step h250 (by decide +kernel : part 76 250 25=107245994566)
  have h300 : sum 76 300=347946426925267 := sum_step h275 (by decide +kernel : part 76 275 25=65478047520)
  have h325 : sum 76 325=348150474940352 := sum_step h300 (by decide +kernel : part 76 300 25=204048015085)
  have h350 : sum 76 350=348388721982314 := sum_step h325 (by decide +kernel : part 76 325 25=238247041962)
  have h375 : sum 76 375=348533192417319 := sum_step h350 (by decide +kernel : part 76 350 25=144470435005)
  have h400 : sum 76 400=348561647094827 := sum_step h375 (by decide +kernel : part 76 375 25=28454677508)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row77 : strongRow 77=true := by
  have h0 : sum 77 0=0 := rfl
  have h25 : sum 77 25=85674301859108 := sum_step h0 (by decide +kernel : part 77 0 25=85674301859108)
  have h50 : sum 77 50=160891993798411 := sum_step h25 (by decide +kernel : part 77 25 25=75217691939303)
  have h75 : sum 77 75=222711231219610 := sum_step h50 (by decide +kernel : part 77 50 25=61819237421199)
  have h100 : sum 77 100=270137400956716 := sum_step h75 (by decide +kernel : part 77 75 25=47426169737106)
  have h125 : sum 77 125=303876180304063 := sum_step h100 (by decide +kernel : part 77 100 25=33738779347347)
  have h150 : sum 77 150=325880077181742 := sum_step h125 (by decide +kernel : part 77 125 25=22003896877679)
  have h175 : sum 77 175=338777166558096 := sum_step h150 (by decide +kernel : part 77 150 25=12897089376354)
  have h200 : sum 77 200=345343719654512 := sum_step h175 (by decide +kernel : part 77 175 25=6566553096416)
  have h225 : sum 77 225=348068426338229 := sum_step h200 (by decide +kernel : part 77 200 25=2724706683717)
  have h250 : sum 77 250=348859026215405 := sum_step h225 (by decide +kernel : part 77 225 25=790599877176)
  have h275 : sum 77 275=348956416861804 := sum_step h250 (by decide +kernel : part 77 250 25=97390646399)
  have h300 : sum 77 300=349029896186019 := sum_step h275 (by decide +kernel : part 77 275 25=73479324215)
  have h325 : sum 77 325=349245562018685 := sum_step h300 (by decide +kernel : part 77 300 25=215665832666)
  have h350 : sum 77 350=349492368108621 := sum_step h325 (by decide +kernel : part 77 325 25=246806089936)
  have h375 : sum 77 375=349640397522754 := sum_step h350 (by decide +kernel : part 77 350 25=148029414133)
  have h400 : sum 77 400=349669335347330 := sum_step h375 (by decide +kernel : part 77 375 25=28937824576)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows72 : rows 72 6=true := by
  change ((((((true && strongRow 72) && strongRow 73) && strongRow 74) && strongRow 75) && strongRow 76) && strongRow 77) = true
  simp only [row72,row73,row74,row75,row76,row77,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
