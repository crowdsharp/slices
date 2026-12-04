import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row114 : strongRow 114=true := by
  have h0 : sum 114 0=0 := rfl
  have h25 : sum 114 25=103269269889257 := sum_step h0 (by decide +kernel : part 114 0 25=103269269889257)
  have h50 : sum 114 50=192898602878050 := sum_step h25 (by decide +kernel : part 114 25 25=89629332988793)
  have h75 : sum 114 75=264400771779452 := sum_step h50 (by decide +kernel : part 114 50 25=71502168901402)
  have h100 : sum 114 100=316527618007344 := sum_step h75 (by decide +kernel : part 114 75 25=52126846227892)
  have h125 : sum 114 125=350872216544944 := sum_step h100 (by decide +kernel : part 114 100 25=34344598537600)
  have h150 : sum 114 150=370853232442906 := sum_step h125 (by decide +kernel : part 114 125 25=19981015897962)
  have h175 : sum 114 175=380708657781479 := sum_step h150 (by decide +kernel : part 114 150 25=9855425338573)
  have h200 : sum 114 200=384488392695757 := sum_step h175 (by decide +kernel : part 114 175 25=3779734914278)
  have h225 : sum 114 225=385381613600561 := sum_step h200 (by decide +kernel : part 114 200 25=893220904804)
  have h250 : sum 114 250=385459806176902 := sum_step h225 (by decide +kernel : part 114 225 25=78192576341)
  have h275 : sum 114 275=385805662262800 := sum_step h250 (by decide +kernel : part 114 250 25=345856085898)
  have h300 : sum 114 300=386524864979691 := sum_step h275 (by decide +kernel : part 114 275 25=719202716891)
  have h325 : sum 114 325=387323043416972 := sum_step h300 (by decide +kernel : part 114 300 25=798178437281)
  have h350 : sum 114 350=387902672755523 := sum_step h325 (by decide +kernel : part 114 325 25=579629338551)
  have h375 : sum 114 375=388158297577491 := sum_step h350 (by decide +kernel : part 114 350 25=255624821968)
  have h400 : sum 114 400=388197756263460 := sum_step h375 (by decide +kernel : part 114 375 25=39458685969)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row115 : strongRow 115=true := by
  have h0 : sum 115 0=0 := rfl
  have h25 : sum 115 25=103767110201660 := sum_step h0 (by decide +kernel : part 115 0 25=103767110201660)
  have h50 : sum 115 50=193796299845609 := sum_step h25 (by decide +kernel : part 115 25 25=90029189643949)
  have h75 : sum 115 75=265544011654541 := sum_step h50 (by decide +kernel : part 115 50 25=71747711808932)
  have h100 : sum 115 100=317780315454383 := sum_step h75 (by decide +kernel : part 115 75 25=52236303799842)
  have h125 : sum 115 125=352110739938153 := sum_step h100 (by decide +kernel : part 115 100 25=34330424483770)
  have h150 : sum 115 150=372017345793917 := sum_step h125 (by decide +kernel : part 115 125 25=19906605855764)
  have h175 : sum 115 175=381782554130916 := sum_step h150 (by decide +kernel : part 115 150 25=9765208336999)
  have h200 : sum 115 200=385485655298388 := sum_step h175 (by decide +kernel : part 115 175 25=3703101167472)
  have h225 : sum 115 225=386342888420590 := sum_step h200 (by decide +kernel : part 115 200 25=857233122202)
  have h250 : sum 115 250=386419370885914 := sum_step h225 (by decide +kernel : part 115 225 25=76482465324)
  have h275 : sum 115 275=386787386920027 := sum_step h250 (by decide +kernel : part 115 250 25=368016034113)
  have h300 : sum 115 300=387531125472069 := sum_step h275 (by decide +kernel : part 115 275 25=743738552042)
  have h325 : sum 115 325=388347023961685 := sum_step h300 (by decide +kernel : part 115 300 25=815898489616)
  have h350 : sum 115 350=388934379672057 := sum_step h325 (by decide +kernel : part 115 325 25=587355710372)
  have h375 : sum 115 375=389191689772725 := sum_step h350 (by decide +kernel : part 115 350 25=257310100668)
  have h400 : sum 115 400=389231159656544 := sum_step h375 (by decide +kernel : part 115 375 25=39469883819)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row116 : strongRow 116=true := by
  have h0 : sum 116 0=0 := rfl
  have h25 : sum 116 25=104264852331184 := sum_step h0 (by decide +kernel : part 116 0 25=104264852331184)
  have h50 : sum 116 50=194692776204565 := sum_step h25 (by decide +kernel : part 116 25 25=90427923873381)
  have h75 : sum 116 75=266691955628462 := sum_step h50 (by decide +kernel : part 116 50 25=71999179423897)
  have h100 : sum 116 100=319036428291492 := sum_step h75 (by decide +kernel : part 116 75 25=52344472663030)
  have h125 : sum 116 125=353351190961559 := sum_step h100 (by decide +kernel : part 116 100 25=34314762670067)
  have h150 : sum 116 150=373181147422998 := sum_step h125 (by decide +kernel : part 116 125 25=19829956461439)
  have h175 : sum 116 175=382850506807730 := sum_step h150 (by decide +kernel : part 116 150 25=9669359384732)
  have h200 : sum 116 200=386482866961913 := sum_step h175 (by decide +kernel : part 116 175 25=3632360154183)
  have h225 : sum 116 225=387302713806211 := sum_step h200 (by decide +kernel : part 116 200 25=819846844298)
  have h250 : sum 116 250=387378862900099 := sum_step h225 (by decide +kernel : part 116 225 25=76149093888)
  have h275 : sum 116 275=387769590978519 := sum_step h250 (by decide +kernel : part 116 250 25=390728078420)
  have h300 : sum 116 300=388538413892122 := sum_step h275 (by decide +kernel : part 116 275 25=768822913603)
  have h325 : sum 116 325=389371799448799 := sum_step h300 (by decide +kernel : part 116 300 25=833385556677)
  have h350 : sum 116 350=389966851518265 := sum_step h325 (by decide +kernel : part 116 325 25=595052069466)
  have h375 : sum 116 375=390225732817152 := sum_step h350 (by decide +kernel : part 116 350 25=258881298887)
  have h400 : sum 116 400=390265199563052 := sum_step h375 (by decide +kernel : part 116 375 25=39466745900)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row117 : strongRow 117=true := by
  have h0 : sum 117 0=0 := rfl
  have h25 : sum 117 25=104767240239087 := sum_step h0 (by decide +kernel : part 117 0 25=104767240239087)
  have h50 : sum 117 50=195602855781733 := sum_step h25 (by decide +kernel : part 117 25 25=90835615542646)
  have h75 : sum 117 75=267859194572242 := sum_step h50 (by decide +kernel : part 117 50 25=72256338790509)
  have h100 : sum 117 100=320317605781289 := sum_step h75 (by decide +kernel : part 117 75 25=52458411209047)
  have h125 : sum 117 125=354634088385955 := sum_step h100 (by decide +kernel : part 117 100 25=34316482604666)
  have h150 : sum 117 150=374387139148796 := sum_step h125 (by decide +kernel : part 117 125 25=19753050762841)
  have h175 : sum 117 175=383969655862770 := sum_step h150 (by decide +kernel : part 117 150 25=9582516713974)
  have h200 : sum 117 200=387533362704375 := sum_step h175 (by decide +kernel : part 117 175 25=3563706841605)
  have h225 : sum 117 225=388318349935592 := sum_step h200 (by decide +kernel : part 117 200 25=784987231217)
  have h250 : sum 117 250=388395316763205 := sum_step h225 (by decide +kernel : part 117 225 25=76966827613)
  have h275 : sum 117 275=388808513088697 := sum_step h250 (by decide +kernel : part 117 250 25=413196325492)
  have h300 : sum 117 300=389602320513380 := sum_step h275 (by decide +kernel : part 117 275 25=793807424683)
  have h325 : sum 117 325=390452915669530 := sum_step h300 (by decide +kernel : part 117 300 25=850595156150)
  have h350 : sum 117 350=391055306188382 := sum_step h325 (by decide +kernel : part 117 325 25=602390518852)
  have h375 : sum 117 375=391315653081603 := sum_step h350 (by decide +kernel : part 117 350 25=260346893221)
  have h400 : sum 117 400=391355100792175 := sum_step h375 (by decide +kernel : part 117 375 25=39447710572)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row118 : strongRow 118=true := by
  have h0 : sum 118 0=0 := rfl
  have h25 : sum 118 25=105268065337133 := sum_step h0 (by decide +kernel : part 118 0 25=105268065337133)
  have h50 : sum 118 50=196499219555881 := sum_step h25 (by decide +kernel : part 118 25 25=91231154218748)
  have h75 : sum 118 75=269018859660135 := sum_step h50 (by decide +kernel : part 118 50 25=72519640104254)
  have h100 : sum 118 100=321576669423765 := sum_step h75 (by decide +kernel : part 118 75 25=52557809763630)
  have h125 : sum 118 125=355875251126815 := sum_step h100 (by decide +kernel : part 118 100 25=34298581703050)
  have h150 : sum 118 150=375554990495340 := sum_step h125 (by decide +kernel : part 118 125 25=19679739368525)
  have h175 : sum 118 175=385044764682500 := sum_step h150 (by decide +kernel : part 118 150 25=9489774187160)
  have h200 : sum 118 200=388536700259646 := sum_step h175 (by decide +kernel : part 118 175 25=3491935577146)
  have h225 : sum 118 225=389286596807764 := sum_step h200 (by decide +kernel : part 118 200 25=749896548118)
  have h250 : sum 118 250=389365912848068 := sum_step h225 (by decide +kernel : part 118 225 25=79316040304)
  have h275 : sum 118 275=389802810508969 := sum_step h250 (by decide +kernel : part 118 250 25=436897660901)
  have h300 : sum 118 300=390622237031244 := sum_step h275 (by decide +kernel : part 118 275 25=819426522275)
  have h325 : sum 118 325=391490027338352 := sum_step h300 (by decide +kernel : part 118 300 25=867790307108)
  have h350 : sum 118 350=392099892613018 := sum_step h325 (by decide +kernel : part 118 325 25=609865274666)
  have h375 : sum 118 375=392361627131662 := sum_step h350 (by decide +kernel : part 118 350 25=261734518644)
  have h400 : sum 118 400=392401039694939 := sum_step h375 (by decide +kernel : part 118 375 25=39412563277)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row119 : strongRow 119=true := by
  have h0 : sum 119 0=0 := rfl
  have h25 : sum 119 25=105768992627764 := sum_step h0 (by decide +kernel : part 119 0 25=105768992627764)
  have h50 : sum 119 50=197404630484525 := sum_step h25 (by decide +kernel : part 119 25 25=91635637856761)
  have h75 : sum 119 75=270181017373891 := sum_step h50 (by decide +kernel : part 119 50 25=72776386889366)
  have h100 : sum 119 100=322837184454917 := sum_step h75 (by decide +kernel : part 119 75 25=52656167081026)
  have h125 : sum 119 125=357128803105734 := sum_step h100 (by decide +kernel : part 119 100 25=34291618650817)
  have h150 : sum 119 150=376733577553665 := sum_step h125 (by decide +kernel : part 119 125 25=19604774447931)
  have h175 : sum 119 175=386129320290968 := sum_step h150 (by decide +kernel : part 119 150 25=9395742737303)
  have h200 : sum 119 200=389549412424220 := sum_step h175 (by decide +kernel : part 119 175 25=3420092133252)
  have h225 : sum 119 225=390265598043376 := sum_step h200 (by decide +kernel : part 119 200 25=716185619156)
  have h250 : sum 119 250=390348216465460 := sum_step h225 (by decide +kernel : part 119 225 25=82618422084)
  have h275 : sum 119 275=390809731023648 := sum_step h250 (by decide +kernel : part 119 250 25=461514558188)
  have h300 : sum 119 300=391654597168735 := sum_step h275 (by decide +kernel : part 119 275 25=844866145087)
  have h325 : sum 119 325=392539490597164 := sum_step h300 (by decide +kernel : part 119 300 25=884893428429)
  have h350 : sum 119 350=393156576613148 := sum_step h325 (by decide +kernel : part 119 325 25=617086015984)
  have h375 : sum 119 375=393419630444478 := sum_step h350 (by decide +kernel : part 119 350 25=263053831330)
  have h400 : sum 119 400=393458993242446 := sum_step h375 (by decide +kernel : part 119 375 25=39362797968)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows114 : rows 114 6=true := by
  change ((((((true && strongRow 114) && strongRow 115) && strongRow 116) && strongRow 117) && strongRow 118) && strongRow 119) = true
  simp only [row114,row115,row116,row117,row118,row119,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
