import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row54 : strongRow 54=true := by
  have h0 : sum 54 0=0 := rfl
  have h25 : sum 54 25=75530237253838 := sum_step h0 (by decide +kernel : part 54 0 25=75530237253838)
  have h50 : sum 54 50=142213106213504 := sum_step h25 (by decide +kernel : part 54 25 25=66682868959666)
  have h75 : sum 54 75=197894763799520 := sum_step h50 (by decide +kernel : part 54 50 25=55681657586016)
  have h100 : sum 54 100=241780606887640 := sum_step h75 (by decide +kernel : part 54 75 25=43885843088120)
  have h125 : sum 54 125=274285714081769 := sum_step h100 (by decide +kernel : part 54 100 25=32505107194129)
  have h150 : sum 54 150=296733949436761 := sum_step h125 (by decide +kernel : part 54 125 25=22448235354992)
  have h175 : sum 54 175=311007905441043 := sum_step h150 (by decide +kernel : part 54 150 25=14273956004282)
  have h200 : sum 54 200=319205285834238 := sum_step h175 (by decide +kernel : part 54 175 25=8197380393195)
  have h225 : sum 54 225=323314065228916 := sum_step h200 (by decide +kernel : part 54 200 25=4108779394678)
  have h250 : sum 54 250=325003431106294 := sum_step h225 (by decide +kernel : part 54 225 25=1689365877378)
  have h275 : sum 54 275=325499559221527 := sum_step h250 (by decide +kernel : part 54 250 25=496128115233)
  have h300 : sum 54 300=325567485206381 := sum_step h275 (by decide +kernel : part 54 275 25=67925984854)
  have h325 : sum 54 325=325593106332192 := sum_step h300 (by decide +kernel : part 54 300 25=25621125811)
  have h350 : sum 54 350=325669302026900 := sum_step h325 (by decide +kernel : part 54 325 25=76195694708)
  have h375 : sum 54 375=325736602041198 := sum_step h350 (by decide +kernel : part 54 350 25=67300014298)
  have h400 : sum 54 400=325752915732537 := sum_step h375 (by decide +kernel : part 54 375 25=16313691339)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row55 : strongRow 55=true := by
  have h0 : sum 55 0=0 := rfl
  have h25 : sum 55 25=75959692071419 := sum_step h0 (by decide +kernel : part 55 0 25=75959692071419)
  have h50 : sum 55 50=142999889878683 := sum_step h25 (by decide +kernel : part 55 25 25=67040197807264)
  have h75 : sum 55 75=198949863416605 := sum_step h50 (by decide +kernel : part 55 50 25=55949973537922)
  have h100 : sum 55 100=242994462869280 := sum_step h75 (by decide +kernel : part 55 75 25=44044599452675)
  have h125 : sum 55 125=275566401224499 := sum_step h100 (by decide +kernel : part 55 100 25=32571938355219)
  have h150 : sum 55 150=298008085021551 := sum_step h125 (by decide +kernel : part 55 125 25=22441683797052)
  have h175 : sum 55 175=312231257767138 := sum_step h150 (by decide +kernel : part 55 150 25=14223172745587)
  have h200 : sum 55 200=320363121345816 := sum_step h175 (by decide +kernel : part 55 175 25=8131863578678)
  have h225 : sum 55 225=324407144811136 := sum_step h200 (by decide +kernel : part 55 200 25=4044023465320)
  have h250 : sum 55 250=326053746555958 := sum_step h225 (by decide +kernel : part 55 225 25=1646601744822)
  have h275 : sum 55 275=326525512134262 := sum_step h250 (by decide +kernel : part 55 250 25=471765578304)
  have h300 : sum 55 300=326586203054811 := sum_step h275 (by decide +kernel : part 55 275 25=60690920549)
  have h325 : sum 55 325=326616027315004 := sum_step h300 (by decide +kernel : part 55 300 25=29824260193)
  have h350 : sum 55 350=326697954070951 := sum_step h325 (by decide +kernel : part 55 325 25=81926755947)
  have h375 : sum 55 375=326768419239267 := sum_step h350 (by decide +kernel : part 55 350 25=70465168316)
  have h400 : sum 55 400=326785310957527 := sum_step h375 (by decide +kernel : part 55 375 25=16891718260)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row56 : strongRow 56=true := by
  have h0 : sum 56 0=0 := rfl
  have h25 : sum 56 25=76388082342911 := sum_step h0 (by decide +kernel : part 56 0 25=76388082342911)
  have h50 : sum 56 50=143799656101365 := sum_step h25 (by decide +kernel : part 56 25 25=67411573758454)
  have h75 : sum 56 75=200011792603134 := sum_step h50 (by decide +kernel : part 56 50 25=56212136501769)
  have h100 : sum 56 100=244214363765029 := sum_step h75 (by decide +kernel : part 56 75 25=44202571161895)
  have h125 : sum 56 125=276856131342653 := sum_step h100 (by decide +kernel : part 56 100 25=32641767577624)
  have h150 : sum 56 150=299293897778031 := sum_step h125 (by decide +kernel : part 56 125 25=22437766435378)
  have h175 : sum 56 175=313467890805560 := sum_step h150 (by decide +kernel : part 56 150 25=14173993027529)
  have h200 : sum 56 200=321528215827786 := sum_step h175 (by decide +kernel : part 56 175 25=8060325022226)
  have h225 : sum 56 225=325516166291209 := sum_step h200 (by decide +kernel : part 56 200 25=3987950463423)
  have h250 : sum 56 250=327118177520455 := sum_step h225 (by decide +kernel : part 56 225 25=1602011229246)
  have h275 : sum 56 275=327566998354203 := sum_step h250 (by decide +kernel : part 56 250 25=448820833748)
  have h300 : sum 56 300=327620605323667 := sum_step h275 (by decide +kernel : part 56 275 25=53606969464)
  have h325 : sum 56 325=327655040178509 := sum_step h300 (by decide +kernel : part 56 300 25=34434854842)
  have h350 : sum 56 350=327742787948941 := sum_step h325 (by decide +kernel : part 56 325 25=87747770432)
  have h375 : sum 56 375=327816509352563 := sum_step h350 (by decide +kernel : part 56 350 25=73721403622)
  have h400 : sum 56 400=327833964231646 := sum_step h375 (by decide +kernel : part 56 375 25=17454879083)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row57 : strongRow 57=true := by
  have h0 : sum 57 0=0 := rfl
  have h25 : sum 57 25=76816472591436 := sum_step h0 (by decide +kernel : part 57 0 25=76816472591436)
  have h50 : sum 57 50=144592828768902 := sum_step h25 (by decide +kernel : part 57 25 25=67776356177466)
  have h75 : sum 57 75=201077179803390 := sum_step h50 (by decide +kernel : part 57 50 25=56484351034488)
  have h100 : sum 57 100=245450031853933 := sum_step h75 (by decide +kernel : part 57 75 25=44372852050543)
  have h125 : sum 57 125=278156095962370 := sum_step h100 (by decide +kernel : part 57 100 25=32706064108437)
  have h150 : sum 57 150=300584525629235 := sum_step h125 (by decide +kernel : part 57 125 25=22428429666865)
  have h175 : sum 57 175=314708339556075 := sum_step h150 (by decide +kernel : part 57 150 25=14123813926840)
  have h200 : sum 57 200=322706003860641 := sum_step h175 (by decide +kernel : part 57 175 25=7997664304566)
  have h225 : sum 57 225=326630839852427 := sum_step h200 (by decide +kernel : part 57 200 25=3924835991786)
  have h250 : sum 57 250=328188621576171 := sum_step h225 (by decide +kernel : part 57 225 25=1557781723744)
  have h275 : sum 57 275=328615073955974 := sum_step h250 (by decide +kernel : part 57 250 25=426452379803)
  have h300 : sum 57 300=328662514296781 := sum_step h275 (by decide +kernel : part 57 275 25=47440340807)
  have h325 : sum 57 325=328702056995926 := sum_step h300 (by decide +kernel : part 57 300 25=39542699145)
  have h350 : sum 57 350=328795893362569 := sum_step h325 (by decide +kernel : part 57 325 25=93836366643)
  have h375 : sum 57 375=328872811644947 := sum_step h350 (by decide +kernel : part 57 350 25=76918282378)
  have h400 : sum 57 400=328890791746005 := sum_step h375 (by decide +kernel : part 57 375 25=17980101058)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row58 : strongRow 58=true := by
  have h0 : sum 58 0=0 := rfl
  have h25 : sum 58 25=77253138118569 := sum_step h0 (by decide +kernel : part 58 0 25=77253138118569)
  have h50 : sum 58 50=145392208544161 := sum_step h25 (by decide +kernel : part 58 25 25=68139070425592)
  have h75 : sum 58 75=202136934750185 := sum_step h50 (by decide +kernel : part 58 50 25=56744726206024)
  have h100 : sum 58 100=246679491521625 := sum_step h75 (by decide +kernel : part 58 75 25=44542556771440)
  have h125 : sum 58 125=279431604289303 := sum_step h100 (by decide +kernel : part 58 100 25=32752112767678)
  have h150 : sum 58 150=301858779209098 := sum_step h125 (by decide +kernel : part 58 125 25=22427174919795)
  have h175 : sum 58 175=315931402798018 := sum_step h150 (by decide +kernel : part 58 150 25=14072623588920)
  have h200 : sum 58 200=323853647206688 := sum_step h175 (by decide +kernel : part 58 175 25=7922244408670)
  have h225 : sum 58 225=327725013125898 := sum_step h200 (by decide +kernel : part 58 200 25=3871365919210)
  have h250 : sum 58 250=329238944827903 := sum_step h225 (by decide +kernel : part 58 225 25=1513931702005)
  have h275 : sum 58 275=329643634975140 := sum_step h250 (by decide +kernel : part 58 250 25=404690147237)
  have h300 : sum 58 300=329685612125927 := sum_step h275 (by decide +kernel : part 58 275 25=41977150787)
  have h325 : sum 58 325=329730698842825 := sum_step h300 (by decide +kernel : part 58 300 25=45086716898)
  have h350 : sum 58 350=329830608441368 := sum_step h325 (by decide +kernel : part 58 325 25=99909598543)
  have h375 : sum 58 375=329910921402974 := sum_step h350 (by decide +kernel : part 58 350 25=80312961606)
  have h400 : sum 58 400=329929494533615 := sum_step h375 (by decide +kernel : part 58 375 25=18573130641)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row59 : strongRow 59=true := by
  have h0 : sum 59 0=0 := rfl
  have h25 : sum 59 25=77691016619129 := sum_step h0 (by decide +kernel : part 59 0 25=77691016619129)
  have h50 : sum 59 50=146200305008832 := sum_step h25 (by decide +kernel : part 59 25 25=68509288389703)
  have h75 : sum 59 75=203191162751995 := sum_step h50 (by decide +kernel : part 59 50 25=56990857743163)
  have h100 : sum 59 100=247902848278029 := sum_step h75 (by decide +kernel : part 59 75 25=44711685526034)
  have h125 : sum 59 125=280743181512326 := sum_step h100 (by decide +kernel : part 59 100 25=32840333234297)
  have h150 : sum 59 150=303131765948492 := sum_step h125 (by decide +kernel : part 59 125 25=22388584436166)
  have h175 : sum 59 175=317152207581185 := sum_step h150 (by decide +kernel : part 59 150 25=14020441632693)
  have h200 : sum 59 200=325024706986908 := sum_step h175 (by decide +kernel : part 59 175 25=7872499405723)
  have h225 : sum 59 225=328823973957420 := sum_step h200 (by decide +kernel : part 59 200 25=3799266970512)
  have h250 : sum 59 250=330294444399880 := sum_step h225 (by decide +kernel : part 59 225 25=1470470442460)
  have h275 : sum 59 275=330679643298271 := sum_step h250 (by decide +kernel : part 59 250 25=385198898391)
  have h300 : sum 59 300=330716814088637 := sum_step h275 (by decide +kernel : part 59 275 25=37170790366)
  have h325 : sum 59 325=330767850894538 := sum_step h300 (by decide +kernel : part 59 300 25=51036805901)
  have h350 : sum 59 350=330873841973287 := sum_step h325 (by decide +kernel : part 59 325 25=105991078749)
  have h375 : sum 59 375=330957447831156 := sum_step h350 (by decide +kernel : part 59 350 25=83605857869)
  have h400 : sum 59 400=330976615241929 := sum_step h375 (by decide +kernel : part 59 375 25=19167410773)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows54 : rows 54 6=true := by
  change ((((((true && strongRow 54) && strongRow 55) && strongRow 56) && strongRow 57) && strongRow 58) && strongRow 59) = true
  simp only [row54,row55,row56,row57,row58,row59,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
