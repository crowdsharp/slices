import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row168 : strongRow 168=true := by
  have h0 : sum 168 0=0 := rfl
  have h25 : sum 168 25=131728366362249 := sum_step h0 (by decide +kernel : part 168 0 25=131728366362249)
  have h50 : sum 168 50=243598403883604 := sum_step h25 (by decide +kernel : part 168 25 25=111870037521355)
  have h75 : sum 168 75=328225649735517 := sum_step h50 (by decide +kernel : part 168 50 25=84627245851913)
  have h100 : sum 168 100=384565070990306 := sum_step h75 (by decide +kernel : part 168 75 25=56339421254789)
  have h125 : sum 168 125=416694597861681 := sum_step h100 (by decide +kernel : part 168 100 25=32129526871375)
  have h150 : sum 168 150=431545518292145 := sum_step h125 (by decide +kernel : part 168 125 25=14850920430464)
  have h175 : sum 168 175=436420189844464 := sum_step h150 (by decide +kernel : part 168 150 25=4874671552319)
  have h200 : sum 168 200=437155480506501 := sum_step h175 (by decide +kernel : part 168 175 25=735290662037)
  have h225 : sum 168 225=437491157856225 := sum_step h200 (by decide +kernel : part 168 200 25=335677349724)
  have h250 : sum 168 250=438899250567684 := sum_step h225 (by decide +kernel : part 168 225 25=1408092711459)
  have h275 : sum 168 275=441065657047444 := sum_step h250 (by decide +kernel : part 168 250 25=2166406479760)
  have h300 : sum 168 300=443187851989214 := sum_step h275 (by decide +kernel : part 168 275 25=2122194941770)
  have h325 : sum 168 325=444674771588829 := sum_step h300 (by decide +kernel : part 168 300 25=1486919599615)
  have h350 : sum 168 350=445405979200293 := sum_step h325 (by decide +kernel : part 168 325 25=731207611464)
  have h375 : sum 168 375=445622653333841 := sum_step h350 (by decide +kernel : part 168 350 25=216674133548)
  have h400 : sum 168 400=445644360023149 := sum_step h375 (by decide +kernel : part 168 375 25=21706689308)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row169 : strongRow 169=true := by
  have h0 : sum 169 0=0 := rfl
  have h25 : sum 169 25=132292149985339 := sum_step h0 (by decide +kernel : part 169 0 25=132292149985339)
  have h50 : sum 169 50=244589974122546 := sum_step h25 (by decide +kernel : part 169 25 25=112297824137207)
  have h75 : sum 169 75=329439237244666 := sum_step h50 (by decide +kernel : part 169 50 25=84849263122120)
  have h100 : sum 169 100=385825330110868 := sum_step h75 (by decide +kernel : part 169 75 25=56386092866202)
  have h125 : sum 169 125=417896252722506 := sum_step h100 (by decide +kernel : part 169 100 25=32070922611638)
  have h150 : sum 169 150=432634609175248 := sum_step h125 (by decide +kernel : part 169 125 25=14738356452742)
  have h175 : sum 169 175=437421857523525 := sum_step h150 (by decide +kernel : part 169 150 25=4787248348277)
  have h200 : sum 169 200=438123681243413 := sum_step h175 (by decide +kernel : part 169 175 25=701823719888)
  have h225 : sum 169 225=438482826034980 := sum_step h200 (by decide +kernel : part 169 200 25=359144791567)
  have h250 : sum 169 250=439935876596624 := sum_step h225 (by decide +kernel : part 169 225 25=1453050561644)
  have h275 : sum 169 275=442141518892016 := sum_step h250 (by decide +kernel : part 169 250 25=2205642295392)
  have h300 : sum 169 300=444285104321643 := sum_step h275 (by decide +kernel : part 169 275 25=2143585429627)
  have h325 : sum 169 325=445776576530198 := sum_step h300 (by decide +kernel : part 169 300 25=1491472208555)
  have h350 : sum 169 350=446504707764742 := sum_step h325 (by decide +kernel : part 169 325 25=728131234544)
  have h375 : sum 169 375=446718530107613 := sum_step h350 (by decide +kernel : part 169 350 25=213822342871)
  have h400 : sum 169 400=446739706566413 := sum_step h375 (by decide +kernel : part 169 375 25=21176458800)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row170 : strongRow 170=true := by
  have h0 : sum 170 0=0 := rfl
  have h25 : sum 170 25=132842826211633 := sum_step h0 (by decide +kernel : part 170 0 25=132842826211633)
  have h50 : sum 170 50=245552619918970 := sum_step h25 (by decide +kernel : part 170 25 25=112709793707337)
  have h75 : sum 170 75=330622751158312 := sum_step h50 (by decide +kernel : part 170 50 25=85070131239342)
  have h100 : sum 170 100=387036822037024 := sum_step h75 (by decide +kernel : part 170 75 25=56414070878712)
  have h125 : sum 170 125=419019961810484 := sum_step h100 (by decide +kernel : part 170 100 25=31983139773460)
  have h150 : sum 170 150=433646209641615 := sum_step h125 (by decide +kernel : part 170 125 25=14626247831131)
  have h175 : sum 170 175=438344328426114 := sum_step h150 (by decide +kernel : part 170 150 25=4698118784499)
  have h200 : sum 170 200=439010830510180 := sum_step h175 (by decide +kernel : part 170 175 25=666502084066)
  have h225 : sum 170 225=439395149712430 := sum_step h200 (by decide +kernel : part 170 200 25=384319202250)
  have h250 : sum 170 250=440894298629331 := sum_step h225 (by decide +kernel : part 170 225 25=1499148916901)
  have h275 : sum 170 275=443140686342069 := sum_step h250 (by decide +kernel : part 170 250 25=2246387712738)
  have h300 : sum 170 300=445305635418749 := sum_step h275 (by decide +kernel : part 170 275 25=2164949076680)
  have h325 : sum 170 325=446801395820194 := sum_step h300 (by decide +kernel : part 170 300 25=1495760401445)
  have h350 : sum 170 350=447526137796442 := sum_step h325 (by decide +kernel : part 170 325 25=724741976248)
  have h375 : sum 170 375=447736990045310 := sum_step h350 (by decide +kernel : part 170 350 25=210852248868)
  have h400 : sum 170 400=447757624656042 := sum_step h375 (by decide +kernel : part 170 375 25=20634610732)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row171 : strongRow 171=true := by
  have h0 : sum 171 0=0 := rfl
  have h25 : sum 171 25=133408321911576 := sum_step h0 (by decide +kernel : part 171 0 25=133408321911576)
  have h50 : sum 171 50=246553389815653 := sum_step h25 (by decide +kernel : part 171 25 25=113145067904077)
  have h75 : sum 171 75=331861961141091 := sum_step h50 (by decide +kernel : part 171 50 25=85308571325438)
  have h100 : sum 171 100=388328575779191 := sum_step h75 (by decide +kernel : part 171 75 25=56466614638100)
  have h125 : sum 171 125=420243747977227 := sum_step h100 (by decide +kernel : part 171 100 25=31915172198036)
  have h150 : sum 171 150=434767572586706 := sum_step h125 (by decide +kernel : part 171 125 25=14523824609479)
  have h175 : sum 171 175=439382591970366 := sum_step h150 (by decide +kernel : part 171 150 25=4615019383660)
  have h200 : sum 171 200=440018177077774 := sum_step h175 (by decide +kernel : part 171 175 25=635585107408)
  have h225 : sum 171 225=440427763408769 := sum_step h200 (by decide +kernel : part 171 200 25=409586330995)
  have h250 : sum 171 250=441972171169828 := sum_step h225 (by decide +kernel : part 171 225 25=1544407761059)
  have h275 : sum 171 275=444257627426022 := sum_step h250 (by decide +kernel : part 171 250 25=2285456256194)
  have h300 : sum 171 300=446442633342460 := sum_step h275 (by decide +kernel : part 171 275 25=2185005916438)
  have h325 : sum 171 325=447942277989552 := sum_step h300 (by decide +kernel : part 171 300 25=1499644647092)
  have h350 : sum 171 350=448663532403102 := sum_step h325 (by decide +kernel : part 171 325 25=721254413550)
  have h375 : sum 171 375=448871481171903 := sum_step h350 (by decide +kernel : part 171 350 25=207948768801)
  have h400 : sum 171 400=448891585302600 := sum_step h375 (by decide +kernel : part 171 375 25=20104130697)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row172 : strongRow 172=true := by
  have h0 : sum 172 0=0 := rfl
  have h25 : sum 172 25=133962898405967 := sum_step h0 (by decide +kernel : part 172 0 25=133962898405967)
  have h50 : sum 172 50=247514491754506 := sum_step h25 (by decide +kernel : part 172 25 25=113551593348539)
  have h75 : sum 172 75=333024821766194 := sum_step h50 (by decide +kernel : part 172 50 25=85510330011688)
  have h100 : sum 172 100=389516507817713 := sum_step h75 (by decide +kernel : part 172 75 25=56491686051519)
  have h125 : sum 172 125=421340195580363 := sum_step h100 (by decide +kernel : part 172 100 25=31823687762650)
  have h150 : sum 172 150=435736109987506 := sum_step h125 (by decide +kernel : part 172 125 25=14395914407143)
  have h175 : sum 172 175=440262745071933 := sum_step h150 (by decide +kernel : part 172 150 25=4526635084427)
  have h200 : sum 172 200=440864224377340 := sum_step h175 (by decide +kernel : part 172 175 25=601479305407)
  have h225 : sum 172 225=441302070824009 := sum_step h200 (by decide +kernel : part 172 200 25=437846446669)
  have h250 : sum 172 250=442894295272159 := sum_step h225 (by decide +kernel : part 172 225 25=1592224448150)
  have h275 : sum 172 275=445220475953822 := sum_step h250 (by decide +kernel : part 172 250 25=2326180681663)
  have h300 : sum 172 300=447426602998373 := sum_step h275 (by decide +kernel : part 172 275 25=2206127044551)
  have h325 : sum 172 325=448929808513326 := sum_step h300 (by decide +kernel : part 172 300 25=1503205514953)
  have h350 : sum 172 350=449647219165111 := sum_step h325 (by decide +kernel : part 172 325 25=717410651785)
  have h375 : sum 172 375=449852088629431 := sum_step h350 (by decide +kernel : part 172 350 25=204869464320)
  have h400 : sum 172 400=449871649382004 := sum_step h375 (by decide +kernel : part 172 375 25=19560752573)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row173 : strongRow 173=true := by
  have h0 : sum 173 0=0 := rfl
  have h25 : sum 173 25=134529671430297 := sum_step h0 (by decide +kernel : part 173 0 25=134529671430297)
  have h50 : sum 173 50=248522403046204 := sum_step h25 (by decide +kernel : part 173 25 25=113992731615907)
  have h75 : sum 173 75=334278519031943 := sum_step h50 (by decide +kernel : part 173 50 25=85756115985739)
  have h100 : sum 173 100=390829892771864 := sum_step h75 (by decide +kernel : part 173 75 25=56551373739921)
  have h125 : sum 173 125=422591352652595 := sum_step h100 (by decide +kernel : part 173 100 25=31761459880731)
  have h150 : sum 173 150=436889854369268 := sum_step h125 (by decide +kernel : part 173 125 25=14298501716673)
  have h175 : sum 173 175=441339158605983 := sum_step h150 (by decide +kernel : part 173 150 25=4449304236715)
  have h200 : sum 173 200=441911712267769 := sum_step h175 (by decide +kernel : part 173 175 25=572553661786)
  have h225 : sum 173 225=442376269304366 := sum_step h200 (by decide +kernel : part 173 200 25=464557036597)
  have h250 : sum 173 250=444013997455435 := sum_step h225 (by decide +kernel : part 173 225 25=1637728151069)
  have h275 : sum 173 275=446378570290627 := sum_step h250 (by decide +kernel : part 173 250 25=2364572835192)
  have h300 : sum 173 300=448603927573265 := sum_step h275 (by decide +kernel : part 173 275 25=2225357282638)
  have h325 : sum 173 325=450110108807410 := sum_step h300 (by decide +kernel : part 173 300 25=1506181234145)
  have h350 : sum 173 350=450823669428863 := sum_step h325 (by decide +kernel : part 173 325 25=713560621453)
  have h375 : sum 173 375=451025557437645 := sum_step h350 (by decide +kernel : part 173 350 25=201888008782)
  have h400 : sum 173 400=451044602518253 := sum_step h375 (by decide +kernel : part 173 375 25=19045080608)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows168 : rows 168 6=true := by
  change ((((((true && strongRow 168) && strongRow 169) && strongRow 170) && strongRow 171) && strongRow 172) && strongRow 173) = true
  simp only [row168,row169,row170,row171,row172,row173,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
