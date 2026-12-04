import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row102 : strongRow 102=true := by
  have h0 : sum 102 0=0 := rfl
  have h25 : sum 102 25=97392789111248 := sum_step h0 (by decide +kernel : part 102 0 25=97392789111248)
  have h50 : sum 102 50=182261122680826 := sum_step h25 (by decide +kernel : part 102 25 25=84868333569578)
  have h75 : sum 102 75=250662495573804 := sum_step h50 (by decide +kernel : part 102 50 25=68401372892978)
  have h100 : sum 102 100=301421234185976 := sum_step h75 (by decide +kernel : part 102 75 25=50758738612172)
  have h125 : sum 102 125=335750700938798 := sum_step h100 (by decide +kernel : part 102 100 25=34329466752822)
  have h150 : sum 102 150=356550778471501 := sum_step h125 (by decide +kernel : part 102 125 25=20800077532703)
  have h175 : sum 102 175=367474357678503 := sum_step h150 (by decide +kernel : part 102 150 25=10923579207002)
  have h200 : sum 102 200=372143859525632 := sum_step h175 (by decide +kernel : part 102 175 25=4669501847129)
  have h225 : sum 102 225=373542824211408 := sum_step h200 (by decide +kernel : part 102 200 25=1398964685776)
  have h250 : sum 102 250=373721592146222 := sum_step h225 (by decide +kernel : part 102 225 25=178767934814)
  have h275 : sum 102 275=373858825715115 := sum_step h250 (by decide +kernel : part 102 250 25=137233568893)
  have h300 : sum 102 300=374304721674017 := sum_step h275 (by decide +kernel : part 102 275 25=445895958902)
  have h325 : sum 102 325=374895292288371 := sum_step h300 (by decide +kernel : part 102 300 25=590570614354)
  have h350 : sum 102 350=375372793892829 := sum_step h325 (by decide +kernel : part 102 325 25=477501604458)
  have h375 : sum 102 375=375602267936893 := sum_step h350 (by decide +kernel : part 102 350 25=229474044064)
  have h400 : sum 102 400=375640361931810 := sum_step h375 (by decide +kernel : part 102 375 25=38093994917)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row103 : strongRow 103=true := by
  have h0 : sum 103 0=0 := rfl
  have h25 : sum 103 25=97877625366178 := sum_step h0 (by decide +kernel : part 103 0 25=97877625366178)
  have h50 : sum 103 50=183141908230508 := sum_step h25 (by decide +kernel : part 103 25 25=85264282864330)
  have h75 : sum 103 75=251799523450608 := sum_step h50 (by decide +kernel : part 103 50 25=68657615220100)
  have h100 : sum 103 100=302674036402971 := sum_step h75 (by decide +kernel : part 103 75 25=50874512952363)
  have h125 : sum 103 125=337022430961747 := sum_step h100 (by decide +kernel : part 103 100 25=34348394558776)
  have h150 : sum 103 150=357759086510521 := sum_step h125 (by decide +kernel : part 103 125 25=20736655548774)
  have h175 : sum 103 175=368597255291996 := sum_step h150 (by decide +kernel : part 103 150 25=10838168781475)
  have h200 : sum 103 200=373189610061277 := sum_step h175 (by decide +kernel : part 103 175 25=4592354769281)
  have h225 : sum 103 225=374543189284770 := sum_step h200 (by decide +kernel : part 103 200 25=1353579223493)
  have h250 : sum 103 250=374707577493901 := sum_step h225 (by decide +kernel : part 103 225 25=164388209131)
  have h275 : sum 103 275=374858431477166 := sum_step h250 (by decide +kernel : part 103 250 25=150853983265)
  have h300 : sum 103 300=375325191803257 := sum_step h275 (by decide +kernel : part 103 275 25=466760326091)
  have h325 : sum 103 325=375932692445686 := sum_step h300 (by decide +kernel : part 103 300 25=607500642429)
  have h350 : sum 103 350=376419086420177 := sum_step h325 (by decide +kernel : part 103 325 25=486393974491)
  have h375 : sum 103 375=376651171365480 := sum_step h350 (by decide +kernel : part 103 350 25=232084945303)
  have h400 : sum 103 400=376689465533768 := sum_step h375 (by decide +kernel : part 103 375 25=38294168288)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row104 : strongRow 104=true := by
  have h0 : sum 104 0=0 := rfl
  have h25 : sum 104 25=98358849218637 := sum_step h0 (by decide +kernel : part 104 0 25=98358849218637)
  have h50 : sum 104 50=184019793115763 := sum_step h25 (by decide +kernel : part 104 25 25=85660943897126)
  have h75 : sum 104 75=252933866174815 := sum_step h50 (by decide +kernel : part 104 50 25=68914073059052)
  have h100 : sum 104 100=303929070010225 := sum_step h75 (by decide +kernel : part 104 75 25=50995203835410)
  have h125 : sum 104 125=338271866544742 := sum_step h100 (by decide +kernel : part 104 100 25=34342796534517)
  have h150 : sum 104 150=358948509537948 := sum_step h125 (by decide +kernel : part 104 125 25=20676642993206)
  have h175 : sum 104 175=369695310582857 := sum_step h150 (by decide +kernel : part 104 150 25=10746801044909)
  have h200 : sum 104 200=374211630396758 := sum_step h175 (by decide +kernel : part 104 175 25=4516319813901)
  have h225 : sum 104 225=375519531961149 := sum_step h200 (by decide +kernel : part 104 200 25=1307901564391)
  have h250 : sum 104 250=375670859550002 := sum_step h225 (by decide +kernel : part 104 225 25=151327588853)
  have h275 : sum 104 275=375836144119506 := sum_step h250 (by decide +kernel : part 104 250 25=165284569504)
  have h300 : sum 104 300=376324199008660 := sum_step h275 (by decide +kernel : part 104 275 25=488054889154)
  have h325 : sum 104 325=376948972105967 := sum_step h300 (by decide +kernel : part 104 300 25=624773097307)
  have h350 : sum 104 350=377444353434065 := sum_step h325 (by decide +kernel : part 104 325 25=495381328098)
  have h375 : sum 104 375=377678986729112 := sum_step h350 (by decide +kernel : part 104 350 25=234633295047)
  have h400 : sum 104 400=377717461192810 := sum_step h375 (by decide +kernel : part 104 375 25=38474463698)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row105 : strongRow 105=true := by
  have h0 : sum 105 0=0 := rfl
  have h25 : sum 105 25=98846970566244 := sum_step h0 (by decide +kernel : part 105 0 25=98846970566244)
  have h50 : sum 105 50=184897109164782 := sum_step h25 (by decide +kernel : part 105 25 25=86050138598538)
  have h75 : sum 105 75=254072409030094 := sum_step h50 (by decide +kernel : part 105 50 25=69175299865312)
  have h100 : sum 105 100=305181186302107 := sum_step h75 (by decide +kernel : part 105 75 25=51108777272013)
  have h125 : sum 105 125=339534412223377 := sum_step h100 (by decide +kernel : part 105 100 25=34353225921270)
  have h150 : sum 105 150=360140955803700 := sum_step h125 (by decide +kernel : part 105 125 25=20606543580323)
  have h175 : sum 105 175=370802408437343 := sum_step h150 (by decide +kernel : part 105 150 25=10661452633643)
  have h200 : sum 105 200=375242329169378 := sum_step h175 (by decide +kernel : part 105 175 25=4439920732035)
  have h225 : sum 105 225=376505892731087 := sum_step h200 (by decide +kernel : part 105 200 25=1263563561709)
  have h250 : sum 105 250=376644852034698 := sum_step h225 (by decide +kernel : part 105 225 25=138959303611)
  have h275 : sum 105 275=376825239787189 := sum_step h250 (by decide +kernel : part 105 250 25=180387752491)
  have h300 : sum 105 300=377334933286704 := sum_step h275 (by decide +kernel : part 105 275 25=509693499515)
  have h325 : sum 105 325=377976800923103 := sum_step h300 (by decide +kernel : part 105 300 25=641867636399)
  have h350 : sum 105 350=378481071053128 := sum_step h325 (by decide +kernel : part 105 325 25=504270130025)
  have h375 : sum 105 375=378718140687509 := sum_step h350 (by decide +kernel : part 105 350 25=237069634381)
  have h400 : sum 105 400=378756780022852 := sum_step h375 (by decide +kernel : part 105 375 25=38639335343)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row106 : strongRow 106=true := by
  have h0 : sum 106 0=0 := rfl
  have h25 : sum 106 25=99333549305810 := sum_step h0 (by decide +kernel : part 106 0 25=99333549305810)
  have h50 : sum 106 50=185780125010900 := sum_step h25 (by decide +kernel : part 106 25 25=86446575705090)
  have h75 : sum 106 75=255222437731960 := sum_step h50 (by decide +kernel : part 106 50 25=69442312721060)
  have h100 : sum 106 100=306449842391713 := sum_step h75 (by decide +kernel : part 106 75 25=51227404659753)
  have h125 : sum 106 125=340806677769980 := sum_step h100 (by decide +kernel : part 106 100 25=34356835378267)
  have h150 : sum 106 150=361351373181406 := sum_step h125 (by decide +kernel : part 106 125 25=20544695411426)
  have h175 : sum 106 175=371924200775350 := sum_step h150 (by decide +kernel : part 106 150 25=10572827593944)
  have h200 : sum 106 200=376292433643198 := sum_step h175 (by decide +kernel : part 106 175 25=4368232867848)
  have h225 : sum 106 225=377512101977041 := sum_step h200 (by decide +kernel : part 106 200 25=1219668333843)
  have h250 : sum 106 250=377640088141837 := sum_step h225 (by decide +kernel : part 106 225 25=127986164796)
  have h275 : sum 106 275=377835730550468 := sum_step h250 (by decide +kernel : part 106 250 25=195642408631)
  have h300 : sum 106 300=378367467185040 := sum_step h275 (by decide +kernel : part 106 275 25=531736634572)
  have h325 : sum 106 325=379026529760907 := sum_step h300 (by decide +kernel : part 106 300 25=659062575867)
  have h350 : sum 106 350=379539568043855 := sum_step h325 (by decide +kernel : part 106 325 25=513038282948)
  have h375 : sum 106 375=379779003426370 := sum_step h350 (by decide +kernel : part 106 350 25=239435382515)
  have h400 : sum 106 400=379817793499969 := sum_step h375 (by decide +kernel : part 106 375 25=38790073599)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row107 : strongRow 107=true := by
  have h0 : sum 107 0=0 := rfl
  have h25 : sum 107 25=99822551560576 := sum_step h0 (by decide +kernel : part 107 0 25=99822551560576)
  have h50 : sum 107 50=186667967941794 := sum_step h25 (by decide +kernel : part 107 25 25=86845416381218)
  have h75 : sum 107 75=256365131194902 := sum_step h50 (by decide +kernel : part 107 50 25=69697163253108)
  have h100 : sum 107 100=307710266774319 := sum_step h75 (by decide +kernel : part 107 75 25=51345135579417)
  have h125 : sum 107 125=342074935030739 := sum_step h100 (by decide +kernel : part 107 100 25=34364668256420)
  have h150 : sum 107 150=362552016483565 := sum_step h125 (by decide +kernel : part 107 125 25=20477081452826)
  have h175 : sum 107 175=373034899727993 := sum_step h150 (by decide +kernel : part 107 150 25=10482883244428)
  have h200 : sum 107 200=377329549531570 := sum_step h175 (by decide +kernel : part 107 175 25=4294649803577)
  have h225 : sum 107 225=378506501565985 := sum_step h200 (by decide +kernel : part 107 200 25=1176952034415)
  have h250 : sum 107 250=378624218185840 := sum_step h225 (by decide +kernel : part 107 225 25=117716619855)
  have h275 : sum 107 275=378836305830959 := sum_step h250 (by decide +kernel : part 107 250 25=212087645119)
  have h300 : sum 107 300=379390130535070 := sum_step h275 (by decide +kernel : part 107 275 25=553824704111)
  have h325 : sum 107 325=380066623417172 := sum_step h300 (by decide +kernel : part 107 300 25=676492882102)
  have h350 : sum 107 350=380588280140511 := sum_step h325 (by decide +kernel : part 107 325 25=521656723339)
  have h375 : sum 107 375=380830001139259 := sum_step h350 (by decide +kernel : part 107 350 25=241720998748)
  have h400 : sum 107 400=380868928925795 := sum_step h375 (by decide +kernel : part 107 375 25=38927786536)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows102 : rows 102 6=true := by
  change ((((((true && strongRow 102) && strongRow 103) && strongRow 104) && strongRow 105) && strongRow 106) && strongRow 107) = true
  simp only [row102,row103,row104,row105,row106,row107,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
