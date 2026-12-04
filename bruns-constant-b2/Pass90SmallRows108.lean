import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row108 : strongRow 108=true := by
  have h0 : sum 108 0=0 := rfl
  have h25 : sum 108 25=100308227181421 := sum_step h0 (by decide +kernel : part 108 0 25=100308227181421)
  have h50 : sum 108 50=187540313903103 := sum_step h25 (by decide +kernel : part 108 25 25=87232086721682)
  have h75 : sum 108 75=257480494771643 := sum_step h50 (by decide +kernel : part 108 50 25=69940180868540)
  have h100 : sum 108 100=308929571382774 := sum_step h75 (by decide +kernel : part 108 75 25=51449076611131)
  have h125 : sum 108 125=343277464145340 := sum_step h100 (by decide +kernel : part 108 100 25=34347892762566)
  have h150 : sum 108 150=363676707541670 := sum_step h125 (by decide +kernel : part 108 125 25=20399243396330)
  have h175 : sum 108 175=374066016576133 := sum_step h150 (by decide +kernel : part 108 150 25=10389309034463)
  have h200 : sum 108 200=378279082382762 := sum_step h175 (by decide +kernel : part 108 175 25=4213065806629)
  have h225 : sum 108 225=379411898957862 := sum_step h200 (by decide +kernel : part 108 200 25=1132816575100)
  have h250 : sum 108 250=379520124949066 := sum_step h225 (by decide +kernel : part 108 225 25=108225991204)
  have h275 : sum 108 275=379750021123088 := sum_step h250 (by decide +kernel : part 108 250 25=229896174022)
  have h300 : sum 108 300=380327124959054 := sum_step h275 (by decide +kernel : part 108 275 25=577103835966)
  have h325 : sum 108 325=381021310092580 := sum_step h300 (by decide +kernel : part 108 300 25=694185133526)
  have h350 : sum 108 350=381551817791396 := sum_step h325 (by decide +kernel : part 108 325 25=530507698816)
  have h375 : sum 108 375=381795833785342 := sum_step h350 (by decide +kernel : part 108 350 25=244015993946)
  have h400 : sum 108 400=381834886039140 := sum_step h375 (by decide +kernel : part 108 375 25=39052253798)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row109 : strongRow 109=true := by
  have h0 : sum 109 0=0 := rfl
  have h25 : sum 109 25=100801347787097 := sum_step h0 (by decide +kernel : part 109 0 25=100801347787097)
  have h50 : sum 109 50=188440244461706 := sum_step h25 (by decide +kernel : part 109 25 25=87638896674609)
  have h75 : sum 109 75=258652050544152 := sum_step h50 (by decide +kernel : part 109 50 25=70211806082446)
  have h100 : sum 109 100=310229478430285 := sum_step h75 (by decide +kernel : part 109 75 25=51577427886133)
  have h125 : sum 109 125=344594622856489 := sum_step h100 (by decide +kernel : part 109 100 25=34365144426204)
  have h150 : sum 109 150=364933962832866 := sum_step h125 (by decide +kernel : part 109 125 25=20339339976377)
  have h175 : sum 109 175=375242837521618 := sum_step h150 (by decide +kernel : part 109 150 25=10308874688752)
  have h200 : sum 109 200=379386366506048 := sum_step h175 (by decide +kernel : part 109 175 25=4143528984430)
  have h225 : sum 109 225=380479352005350 := sum_step h200 (by decide +kernel : part 109 200 25=1092985499302)
  have h250 : sum 109 250=380580044934415 := sum_step h225 (by decide +kernel : part 109 225 25=100692929065)
  have h275 : sum 109 275=380827026165888 := sum_step h250 (by decide +kernel : part 109 250 25=246981231473)
  have h300 : sum 109 300=381426612214851 := sum_step h275 (by decide +kernel : part 109 275 25=599586048963)
  have h325 : sum 109 325=382137675343962 := sum_step h300 (by decide +kernel : part 109 300 25=711063129111)
  have h350 : sum 109 350=382676466583116 := sum_step h325 (by decide +kernel : part 109 325 25=538791239154)
  have h375 : sum 109 375=382922566487379 := sum_step h350 (by decide +kernel : part 109 350 25=246099904263)
  have h400 : sum 109 400=382961721970323 := sum_step h375 (by decide +kernel : part 109 375 25=39155482944)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row110 : strongRow 110=true := by
  have h0 : sum 110 0=0 := rfl
  have h25 : sum 110 25=101290211129044 := sum_step h0 (by decide +kernel : part 110 0 25=101290211129044)
  have h50 : sum 110 50=189320536912260 := sum_step h25 (by decide +kernel : part 110 25 25=88030325783216)
  have h75 : sum 110 75=259780176374437 := sum_step h50 (by decide +kernel : part 110 50 25=70459639462177)
  have h100 : sum 110 100=311465759154097 := sum_step h75 (by decide +kernel : part 110 75 25=51685582779660)
  have h125 : sum 110 125=345817406353441 := sum_step h100 (by decide +kernel : part 110 100 25=34351647199344)
  have h150 : sum 110 150=366081522177960 := sum_step h125 (by decide +kernel : part 110 125 25=20264115824519)
  have h175 : sum 110 175=376296389302573 := sum_step h150 (by decide +kernel : part 110 150 25=10214867124613)
  have h200 : sum 110 200=380363300320435 := sum_step h175 (by decide +kernel : part 110 175 25=4066911017862)
  have h225 : sum 110 225=381413887585097 := sum_step h200 (by decide +kernel : part 110 200 25=1050587264662)
  have h250 : sum 110 250=381507786693931 := sum_step h225 (by decide +kernel : part 110 225 25=93899108834)
  have h275 : sum 110 275=381773833947629 := sum_step h250 (by decide +kernel : part 110 250 25=266047253698)
  have h300 : sum 110 300=382396801132621 := sum_step h275 (by decide +kernel : part 110 275 25=622967184992)
  have h325 : sum 110 325=383125631492987 := sum_step h300 (by decide +kernel : part 110 300 25=728830360366)
  have h350 : sum 110 350=383672936922428 := sum_step h325 (by decide +kernel : part 110 325 25=547305429441)
  have h375 : sum 110 375=383921133212795 := sum_step h350 (by decide +kernel : part 110 350 25=248196290367)
  have h400 : sum 110 400=383960383720333 := sum_step h375 (by decide +kernel : part 110 375 25=39250507538)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row111 : strongRow 111=true := by
  have h0 : sum 111 0=0 := rfl
  have h25 : sum 111 25=101784123888326 := sum_step h0 (by decide +kernel : part 111 0 25=101784123888326)
  have h50 : sum 111 50=190219251036094 := sum_step h25 (by decide +kernel : part 111 25 25=88435127147768)
  have h75 : sum 111 75=260950538083449 := sum_step h50 (by decide +kernel : part 111 50 25=70731287047355)
  have h100 : sum 111 100=312749675950940 := sum_step h75 (by decide +kernel : part 111 75 25=51799137867491)
  have h125 : sum 111 125=347104655488018 := sum_step h100 (by decide +kernel : part 111 100 25=34354979537078)
  have h150 : sum 111 150=367311584519479 := sum_step h125 (by decide +kernel : part 111 125 25=20206929031461)
  have h175 : sum 111 175=377438722181018 := sum_step h150 (by decide +kernel : part 111 150 25=10127137661539)
  have h200 : sum 111 200=381434800346925 := sum_step h175 (by decide +kernel : part 111 175 25=3996078165907)
  have h225 : sum 111 225=382446575196439 := sum_step h200 (by decide +kernel : part 111 200 25=1011774849514)
  have h250 : sum 111 250=382534756890018 := sum_step h225 (by decide +kernel : part 111 225 25=88181693579)
  have h275 : sum 111 275=382819685913903 := sum_step h250 (by decide +kernel : part 111 250 25=284929023885)
  have h300 : sum 111 300=383465770065120 := sum_step h275 (by decide +kernel : part 111 275 25=646084151217)
  have h325 : sum 111 325=384211733042110 := sum_step h300 (by decide +kernel : part 111 300 25=745962976990)
  have h350 : sum 111 350=384767220661164 := sum_step h325 (by decide +kernel : part 111 325 25=555487619054)
  have h375 : sum 111 375=385017392665511 := sum_step h350 (by decide +kernel : part 111 350 25=250172004347)
  have h400 : sum 111 400=385056717523135 := sum_step h375 (by decide +kernel : part 111 375 25=39324857624)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row112 : strongRow 112=true := by
  have h0 : sum 112 0=0 := rfl
  have h25 : sum 112 25=102279308085719 := sum_step h0 (by decide +kernel : part 112 0 25=102279308085719)
  have h50 : sum 112 50=191111717377661 := sum_step h25 (by decide +kernel : part 112 25 25=88832409291942)
  have h75 : sum 112 75=262090274387457 := sum_step h50 (by decide +kernel : part 112 50 25=70978557009796)
  have h100 : sum 112 100=314001986670464 := sum_step h75 (by decide +kernel : part 112 75 25=51911712283007)
  have h125 : sum 112 125=348352569452806 := sum_step h100 (by decide +kernel : part 112 100 25=34350582782342)
  have h150 : sum 112 150=368482005039565 := sum_step h125 (by decide +kernel : part 112 125 25=20129435586759)
  have h175 : sum 112 175=378517374701723 := sum_step h150 (by decide +kernel : part 112 150 25=10035369662158)
  have h200 : sum 112 200=382439589589821 := sum_step h175 (by decide +kernel : part 112 175 25=3922214888098)
  have h225 : sum 112 225=383411355775120 := sum_step h200 (by decide +kernel : part 112 200 25=971766185299)
  have h250 : sum 112 250=383494829957213 := sum_step h225 (by decide +kernel : part 112 225 25=83474182093)
  have h275 : sum 112 275=383799603097261 := sum_step h250 (by decide +kernel : part 112 250 25=304773140048)
  have h300 : sum 112 300=384469947605657 := sum_step h275 (by decide +kernel : part 112 275 25=670344508396)
  have h325 : sum 112 325=385233462127595 := sum_step h300 (by decide +kernel : part 112 300 25=763514521938)
  have h350 : sum 112 350=385797070418515 := sum_step h325 (by decide +kernel : part 112 325 25=563608290920)
  have h375 : sum 112 375=386049158866158 := sum_step h350 (by decide +kernel : part 112 350 25=252088447643)
  have h400 : sum 112 400=386088544247005 := sum_step h375 (by decide +kernel : part 112 375 25=39385380847)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row113 : strongRow 113=true := by
  have h0 : sum 113 0=0 := rfl
  have h25 : sum 113 25=102779542235602 := sum_step h0 (by decide +kernel : part 113 0 25=102779542235602)
  have h50 : sum 113 50=192012929650347 := sum_step h25 (by decide +kernel : part 113 25 25=89233387414745)
  have h75 : sum 113 75=263237603084843 := sum_step h50 (by decide +kernel : part 113 50 25=71224673434496)
  have h100 : sum 113 100=315273836651839 := sum_step h75 (by decide +kernel : part 113 75 25=52036233566996)
  have h125 : sum 113 125=349625191415522 := sum_step h100 (by decide +kernel : part 113 100 25=34351354763683)
  have h150 : sum 113 150=369677043939361 := sum_step h125 (by decide +kernel : part 113 125 25=20051852523839)
  have h175 : sum 113 175=379622837598828 := sum_step h150 (by decide +kernel : part 113 150 25=9945793659467)
  have h200 : sum 113 200=383476981515053 := sum_step h175 (by decide +kernel : part 113 175 25=3854143916225)
  have h225 : sum 113 225=384409350072716 := sum_step h200 (by decide +kernel : part 113 200 25=932368557663)
  have h250 : sum 113 250=384488841237651 := sum_step h225 (by decide +kernel : part 113 225 25=79491164935)
  have h275 : sum 113 275=384813304861068 := sum_step h250 (by decide +kernel : part 113 250 25=324463623417)
  have h300 : sum 113 300=385507917787277 := sum_step h275 (by decide +kernel : part 113 275 25=694612926209)
  have h325 : sum 113 325=386289184883999 := sum_step h300 (by decide +kernel : part 113 300 25=781267096722)
  have h350 : sum 113 350=386860616126063 := sum_step h325 (by decide +kernel : part 113 325 25=571431242064)
  have h375 : sum 113 375=387114492347584 := sum_step h350 (by decide +kernel : part 113 350 25=253876221521)
  have h400 : sum 113 400=387153922275213 := sum_step h375 (by decide +kernel : part 113 375 25=39429927629)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows108 : rows 108 6=true := by
  change ((((((true && strongRow 108) && strongRow 109) && strongRow 110) && strongRow 111) && strongRow 112) && strongRow 113) = true
  simp only [row108,row109,row110,row111,row112,row113,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
