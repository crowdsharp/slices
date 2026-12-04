import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row150 : strongRow 150=true := by
  have h0 : sum 150 0=0 := rfl
  have h25 : sum 150 25=121880389057767 := sum_step h0 (by decide +kernel : part 150 0 25=121880389057767)
  have h50 : sum 150 50=226198391318351 := sum_step h25 (by decide +kernel : part 150 25 25=104318002260584)
  have h75 : sum 150 75=306610817507558 := sum_step h50 (by decide +kernel : part 150 50 25=80412426189207)
  have h100 : sum 150 100=361920668876264 := sum_step h75 (by decide +kernel : part 150 75 25=55309851368706)
  have h125 : sum 150 125=395173336902300 := sum_step h100 (by decide +kernel : part 150 100 25=33252668026036)
  have h150 : sum 150 150=411941447216152 := sum_step h125 (by decide +kernel : part 150 125 25=16768110313852)
  have h175 : sum 150 175=418429159063256 := sum_step h150 (by decide +kernel : part 150 150 25=6487711847104)
  have h200 : sum 150 200=419940450993818 := sum_step h175 (by decide +kernel : part 150 175 25=1511291930562)
  have h225 : sum 150 225=420074808929474 := sum_step h200 (by decide +kernel : part 150 200 25=134357935656)
  have h250 : sum 150 250=420775832453492 := sum_step h225 (by decide +kernel : part 150 225 25=701023524018)
  have h275 : sum 150 275=422236951941184 := sum_step h250 (by decide +kernel : part 150 250 25=1461119487692)
  have h300 : sum 150 300=423922481194677 := sum_step h275 (by decide +kernel : part 150 275 25=1685529253493)
  have h325 : sum 150 325=425264075131488 := sum_step h300 (by decide +kernel : part 150 300 25=1341593936811)
  have h350 : sum 150 350=426013863859665 := sum_step h325 (by decide +kernel : part 150 325 25=749788728177)
  have h375 : sum 150 375=426271272267729 := sum_step h350 (by decide +kernel : part 150 350 25=257408408064)
  have h400 : sum 150 400=426302064691408 := sum_step h375 (by decide +kernel : part 150 375 25=30792423679)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row151 : strongRow 151=true := by
  have h0 : sum 151 0=0 := rfl
  have h25 : sum 151 25=122418423664267 := sum_step h0 (by decide +kernel : part 151 0 25=122418423664267)
  have h50 : sum 151 50=227166740910429 := sum_step h25 (by decide +kernel : part 151 25 25=104748317246162)
  have h75 : sum 151 75=307828772230403 := sum_step h50 (by decide +kernel : part 151 50 25=80662031319974)
  have h100 : sum 151 100=363215015792378 := sum_step h75 (by decide +kernel : part 151 75 25=55386243561975)
  have h125 : sum 151 125=396428378905417 := sum_step h100 (by decide +kernel : part 151 100 25=33213363113039)
  have h150 : sum 151 150=413097519416133 := sum_step h125 (by decide +kernel : part 151 125 25=16669140510716)
  have h175 : sum 151 175=419496920114700 := sum_step h150 (by decide +kernel : part 151 150 25=6399400698567)
  have h200 : sum 151 200=420958332280420 := sum_step h175 (by decide +kernel : part 151 175 25=1461412165720)
  have h225 : sum 151 225=421093416473251 := sum_step h200 (by decide +kernel : part 151 200 25=135084192831)
  have h250 : sum 151 250=421827567896306 := sum_step h225 (by decide +kernel : part 151 225 25=734151423055)
  have h275 : sum 151 275=423325835428801 := sum_step h250 (by decide +kernel : part 151 250 25=1498267532495)
  have h300 : sum 151 300=425037238087398 := sum_step h275 (by decide +kernel : part 151 275 25=1711402658597)
  have h325 : sum 151 325=426389690066414 := sum_step h300 (by decide +kernel : part 151 300 25=1352451979016)
  have h350 : sum 151 350=427140367061756 := sum_step h325 (by decide +kernel : part 151 325 25=750676995342)
  have h375 : sum 151 375=427396141603521 := sum_step h350 (by decide +kernel : part 151 350 25=255774541765)
  have h400 : sum 151 400=427426490026370 := sum_step h375 (by decide +kernel : part 151 375 25=30348422849)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row152 : strongRow 152=true := by
  have h0 : sum 152 0=0 := rfl
  have h25 : sum 152 25=122957056981857 := sum_step h0 (by decide +kernel : part 152 0 25=122957056981857)
  have h50 : sum 152 50=228113166440725 := sum_step h25 (by decide +kernel : part 152 25 25=105156109458868)
  have h75 : sum 152 75=309015914714286 := sum_step h50 (by decide +kernel : part 152 50 25=80902748273561)
  have h100 : sum 152 100=364469154568166 := sum_step h75 (by decide +kernel : part 152 75 25=55453239853880)
  have h125 : sum 152 125=397614679617455 := sum_step h100 (by decide +kernel : part 152 100 25=33145525049289)
  have h150 : sum 152 150=414180860732018 := sum_step h125 (by decide +kernel : part 152 125 25=16566181114563)
  have h175 : sum 152 175=420487691495518 := sum_step h150 (by decide +kernel : part 152 150 25=6306830763500)
  have h200 : sum 152 200=421899894490698 := sum_step h175 (by decide +kernel : part 152 175 25=1412202995180)
  have h225 : sum 152 225=422036162888171 := sum_step h200 (by decide +kernel : part 152 200 25=136268397473)
  have h250 : sum 152 250=422804691373174 := sum_step h225 (by decide +kernel : part 152 225 25=768528485003)
  have h275 : sum 152 275=424341281638149 := sum_step h250 (by decide +kernel : part 152 250 25=1536590264975)
  have h300 : sum 152 300=426079023733698 := sum_step h275 (by decide +kernel : part 152 275 25=1737742095549)
  have h325 : sum 152 325=427442198229461 := sum_step h300 (by decide +kernel : part 152 300 25=1363174495763)
  have h350 : sum 152 350=428193536275419 := sum_step h325 (by decide +kernel : part 152 325 25=751338045958)
  have h375 : sum 152 375=428447603299386 := sum_step h350 (by decide +kernel : part 152 350 25=254067023967)
  have h400 : sum 152 400=428477475872258 := sum_step h375 (by decide +kernel : part 152 375 25=29872572872)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row153 : strongRow 153=true := by
  have h0 : sum 153 0=0 := rfl
  have h25 : sum 153 25=123502303078261 := sum_step h0 (by decide +kernel : part 153 0 25=123502303078261)
  have h50 : sum 153 50=229081887311747 := sum_step h25 (by decide +kernel : part 153 25 25=105579584233486)
  have h75 : sum 153 75=310217305439654 := sum_step h50 (by decide +kernel : part 153 50 25=81135418127907)
  have h100 : sum 153 100=365736758210325 := sum_step h75 (by decide +kernel : part 153 75 25=55519452770671)
  have h125 : sum 153 125=398834285730255 := sum_step h100 (by decide +kernel : part 153 100 25=33097527519930)
  have h150 : sum 153 150=415300855583075 := sum_step h125 (by decide +kernel : part 153 125 25=16466569852820)
  have h175 : sum 153 175=421514189255522 := sum_step h150 (by decide +kernel : part 153 150 25=6213333672447)
  have h200 : sum 153 200=422878044025812 := sum_step h175 (by decide +kernel : part 153 175 25=1363854770290)
  have h225 : sum 153 225=423017677698296 := sum_step h200 (by decide +kernel : part 153 200 25=139633672484)
  have h250 : sum 153 250=423821232024431 := sum_step h225 (by decide +kernel : part 153 225 25=803554326135)
  have h275 : sum 153 275=425396294877038 := sum_step h250 (by decide +kernel : part 153 250 25=1575062852607)
  have h300 : sum 153 300=427159682919823 := sum_step h275 (by decide +kernel : part 153 275 25=1763388042785)
  have h325 : sum 153 325=428533002387340 := sum_step h300 (by decide +kernel : part 153 300 25=1373319467517)
  have h350 : sum 153 350=429284775607803 := sum_step h325 (by decide +kernel : part 153 325 25=751773220463)
  have h375 : sum 153 375=429537040420254 := sum_step h350 (by decide +kernel : part 153 350 25=252264812451)
  have h400 : sum 153 400=429566443989489 := sum_step h375 (by decide +kernel : part 153 375 25=29403569235)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row154 : strongRow 154=true := by
  have h0 : sum 154 0=0 := rfl
  have h25 : sum 154 25=124039410185742 := sum_step h0 (by decide +kernel : part 154 0 25=124039410185742)
  have h50 : sum 154 50=230030655442058 := sum_step h25 (by decide +kernel : part 154 25 25=105991245256316)
  have h75 : sum 154 75=311413783551038 := sum_step h50 (by decide +kernel : part 154 50 25=81383128108980)
  have h100 : sum 154 100=366989823452514 := sum_step h75 (by decide +kernel : part 154 75 25=55576039901476)
  have h125 : sum 154 125=400031765855322 := sum_step h100 (by decide +kernel : part 154 100 25=33041942402808)
  have h150 : sum 154 150=416392793369163 := sum_step h125 (by decide +kernel : part 154 125 25=16361027513841)
  have h175 : sum 154 175=422513795191623 := sum_step h150 (by decide +kernel : part 154 150 25=6121001822460)
  have h200 : sum 154 200=423830723736256 := sum_step h175 (by decide +kernel : part 154 175 25=1316928544633)
  have h225 : sum 154 225=423973696237283 := sum_step h200 (by decide +kernel : part 154 200 25=142972501027)
  have h250 : sum 154 250=424813007875336 := sum_step h225 (by decide +kernel : part 154 225 25=839311638053)
  have h275 : sum 154 275=426426369716218 := sum_step h250 (by decide +kernel : part 154 250 25=1613361840882)
  have h300 : sum 154 300=428215994515254 := sum_step h275 (by decide +kernel : part 154 275 25=1789624799036)
  have h325 : sum 154 325=429599254395360 := sum_step h300 (by decide +kernel : part 154 300 25=1383259880106)
  have h350 : sum 154 350=430351252635487 := sum_step h325 (by decide +kernel : part 154 325 25=751998240127)
  have h375 : sum 154 375=430601623905570 := sum_step h350 (by decide +kernel : part 154 350 25=250371270083)
  have h400 : sum 154 400=430630553195456 := sum_step h375 (by decide +kernel : part 154 375 25=28929289886)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row155 : strongRow 155=true := by
  have h0 : sum 155 0=0 := rfl
  have h25 : sum 155 25=124580589872666 := sum_step h0 (by decide +kernel : part 155 0 25=124580589872666)
  have h50 : sum 155 50=230986879918662 := sum_step h25 (by decide +kernel : part 155 25 25=106406290045996)
  have h75 : sum 155 75=312601240770626 := sum_step h50 (by decide +kernel : part 155 50 25=81614360851964)
  have h100 : sum 155 100=368232876806933 := sum_step h75 (by decide +kernel : part 155 75 25=55631636036307)
  have h125 : sum 155 125=401217846223080 := sum_step h100 (by decide +kernel : part 155 100 25=32984969416147)
  have h150 : sum 155 150=417472880112797 := sum_step h125 (by decide +kernel : part 155 125 25=16255033889717)
  have h175 : sum 155 175=423500810537615 := sum_step h150 (by decide +kernel : part 155 150 25=6027930424818)
  have h200 : sum 155 200=424768790416396 := sum_step h175 (by decide +kernel : part 155 175 25=1267979878781)
  have h225 : sum 155 225=424917509956517 := sum_step h200 (by decide +kernel : part 155 200 25=148719540121)
  have h250 : sum 155 250=425793227196338 := sum_step h225 (by decide +kernel : part 155 225 25=875717239821)
  have h275 : sum 155 275=427446455454681 := sum_step h250 (by decide +kernel : part 155 250 25=1653228258343)
  have h300 : sum 155 300=429261274472351 := sum_step h275 (by decide +kernel : part 155 275 25=1814819017670)
  have h325 : sum 155 325=430654254623692 := sum_step h300 (by decide +kernel : part 155 300 25=1392980151341)
  have h350 : sum 155 350=431406221871931 := sum_step h325 (by decide +kernel : part 155 325 25=751967248239)
  have h375 : sum 155 375=431654634261031 := sum_step h350 (by decide +kernel : part 155 350 25=248412389100)
  have h400 : sum 155 400=431683069562121 := sum_step h375 (by decide +kernel : part 155 375 25=28435301090)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows150 : rows 150 6=true := by
  change ((((((true && strongRow 150) && strongRow 151) && strongRow 152) && strongRow 153) && strongRow 154) && strongRow 155) = true
  simp only [row150,row151,row152,row153,row154,row155,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
