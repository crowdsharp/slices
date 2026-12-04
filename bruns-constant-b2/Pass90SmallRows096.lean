import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row96 : strongRow 96=true := by
  have h0 : sum 96 0=0 := rfl
  have h25 : sum 96 25=94514671507503 := sum_step h0 (by decide +kernel : part 96 0 25=94514671507503)
  have h50 : sum 96 50=177031226338970 := sum_step h25 (by decide +kernel : part 96 25 25=82516554831467)
  have h75 : sum 96 75=243865598964575 := sum_step h50 (by decide +kernel : part 96 50 25=66834372625605)
  have h100 : sum 96 100=293873039083609 := sum_step h75 (by decide +kernel : part 96 75 25=50007440119034)
  have h125 : sum 96 125=328137386141343 := sum_step h100 (by decide +kernel : part 96 100 25=34264347057734)
  have h150 : sum 96 150=349285499050324 := sum_step h125 (by decide +kernel : part 96 125 25=21148112908981)
  have h175 : sum 96 175=360718505992068 := sum_step h150 (by decide +kernel : part 96 150 25=11433006941744)
  have h200 : sum 96 200=365840736340187 := sum_step h175 (by decide +kernel : part 96 175 25=5122230348119)
  have h225 : sum 96 225=367528708878583 := sum_step h200 (by decide +kernel : part 96 200 25=1687972538396)
  have h250 : sum 96 250=367812557571289 := sum_step h225 (by decide +kernel : part 96 225 25=283848692706)
  have h275 : sum 96 275=367886249165131 := sum_step h250 (by decide +kernel : part 96 250 25=73691593842)
  have h300 : sum 96 300=368216018419219 := sum_step h275 (by decide +kernel : part 96 275 25=329769254088)
  have h325 : sum 96 325=368706225078000 := sum_step h300 (by decide +kernel : part 96 300 25=490206658781)
  have h350 : sum 96 350=369128699981912 := sum_step h325 (by decide +kernel : part 96 325 25=422474903912)
  have h375 : sum 96 375=369341242994864 := sum_step h350 (by decide +kernel : part 96 350 25=212543012952)
  have h400 : sum 96 400=369377864764107 := sum_step h375 (by decide +kernel : part 96 375 25=36621769243)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row97 : strongRow 97=true := by
  have h0 : sum 97 0=0 := rfl
  have h25 : sum 97 25=94990446163817 := sum_step h0 (by decide +kernel : part 97 0 25=94990446163817)
  have h50 : sum 97 50=177903780497608 := sum_step h25 (by decide +kernel : part 97 25 25=82913334333791)
  have h75 : sum 97 75=245002241692704 := sum_step h50 (by decide +kernel : part 97 50 25=67098461195096)
  have h100 : sum 97 100=295137325424561 := sum_step h75 (by decide +kernel : part 97 75 25=50135083731857)
  have h125 : sum 97 125=329416560355855 := sum_step h100 (by decide +kernel : part 97 100 25=34279234931294)
  have h150 : sum 97 150=350516502962831 := sum_step h125 (by decide +kernel : part 97 125 25=21099942606976)
  have h175 : sum 97 175=361861706337815 := sum_step h150 (by decide +kernel : part 97 150 25=11345203374984)
  have h200 : sum 97 200=366909247508297 := sum_step h175 (by decide +kernel : part 97 175 25=5047541170482)
  have h225 : sum 97 225=368549338834232 := sum_step h200 (by decide +kernel : part 97 200 25=1640091325935)
  have h250 : sum 97 250=368814098478166 := sum_step h225 (by decide +kernel : part 97 225 25=264759643934)
  have h275 : sum 97 275=368895832369023 := sum_step h250 (by decide +kernel : part 97 250 25=81733890857)
  have h300 : sum 97 300=369243781459190 := sum_step h275 (by decide +kernel : part 97 275 25=347949090167)
  have h325 : sum 97 325=369750277802813 := sum_step h300 (by decide +kernel : part 97 300 25=506496343623)
  have h350 : sum 97 350=370182037303717 := sum_step h325 (by decide +kernel : part 97 325 25=431759500904)
  have h375 : sum 97 375=370397555623614 := sum_step h350 (by decide +kernel : part 97 350 25=215518319897)
  have h400 : sum 97 400=370434454357460 := sum_step h375 (by decide +kernel : part 97 375 25=36898733846)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row98 : strongRow 98=true := by
  have h0 : sum 98 0=0 := rfl
  have h25 : sum 98 25=95469524713056 := sum_step h0 (by decide +kernel : part 98 0 25=95469524713056)
  have h50 : sum 98 50=178771800478337 := sum_step h25 (by decide +kernel : part 98 25 25=83302275765281)
  have h75 : sum 98 75=246128109673373 := sum_step h50 (by decide +kernel : part 98 50 25=67356309195036)
  have h100 : sum 98 100=296384048607380 := sum_step h75 (by decide +kernel : part 98 75 25=50255938934007)
  have h125 : sum 98 125=330683007204984 := sum_step h100 (by decide +kernel : part 98 100 25=34298958597604)
  have h150 : sum 98 150=351724896484275 := sum_step h125 (by decide +kernel : part 98 125 25=21041889279291)
  have h175 : sum 98 175=362987281528996 := sum_step h150 (by decide +kernel : part 98 150 25=11262385044721)
  have h200 : sum 98 200=367956992682143 := sum_step h175 (by decide +kernel : part 98 175 25=4969711153147)
  have h225 : sum 98 225=369547142433876 := sum_step h200 (by decide +kernel : part 98 200 25=1590149751733)
  have h250 : sum 98 250=369793117200102 := sum_step h225 (by decide +kernel : part 98 225 25=245974766226)
  have h275 : sum 98 275=369884104002400 := sum_step h250 (by decide +kernel : part 98 250 25=90986802298)
  have h300 : sum 98 300=370251119620904 := sum_step h275 (by decide +kernel : part 98 275 25=367015618504)
  have h325 : sum 98 325=370774011581845 := sum_step h300 (by decide +kernel : part 98 300 25=522891960941)
  have h350 : sum 98 350=371214927749450 := sum_step h325 (by decide +kernel : part 98 325 25=440916167605)
  have h375 : sum 98 375=371433407836768 := sum_step h350 (by decide +kernel : part 98 350 25=218480087318)
  have h400 : sum 98 400=371470580837712 := sum_step h375 (by decide +kernel : part 98 375 25=37173000944)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row99 : strongRow 99=true := by
  have h0 : sum 99 0=0 := rfl
  have h25 : sum 99 25=95950665250780 := sum_step h0 (by decide +kernel : part 99 0 25=95950665250780)
  have h50 : sum 99 50=179644597470182 := sum_step h25 (by decide +kernel : part 99 25 25=83693932219402)
  have h75 : sum 99 75=247257716279336 := sum_step h50 (by decide +kernel : part 99 50 25=67613118809154)
  have h100 : sum 99 100=297651294969031 := sum_step h75 (by decide +kernel : part 99 75 25=50393578689695)
  have h125 : sum 99 125=331951064255315 := sum_step h100 (by decide +kernel : part 99 100 25=34299769286284)
  have h150 : sum 99 150=352939618085026 := sum_step h125 (by decide +kernel : part 99 125 25=20988553829711)
  have h175 : sum 99 175=364118619931942 := sum_step h150 (by decide +kernel : part 99 150 25=11179001846916)
  have h200 : sum 99 200=369009751067412 := sum_step h175 (by decide +kernel : part 99 175 25=4891131135470)
  have h225 : sum 99 225=370554296989637 := sum_step h200 (by decide +kernel : part 99 200 25=1544545922225)
  have h250 : sum 99 250=370781679745520 := sum_step h225 (by decide +kernel : part 99 225 25=227382755883)
  have h275 : sum 99 275=370883042143327 := sum_step h250 (by decide +kernel : part 99 250 25=101362397807)
  have h300 : sum 99 300=371268621108887 := sum_step h275 (by decide +kernel : part 99 275 25=385578965560)
  have h325 : sum 99 325=371808680637141 := sum_step h300 (by decide +kernel : part 99 300 25=540059528254)
  have h350 : sum 99 350=372258707434949 := sum_step h325 (by decide +kernel : part 99 325 25=450026797808)
  have h375 : sum 99 375=372480030570958 := sum_step h350 (by decide +kernel : part 99 350 25=221323136009)
  have h400 : sum 99 400=372517452243587 := sum_step h375 (by decide +kernel : part 99 375 25=37421672629)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row100 : strongRow 100=true := by
  have h0 : sum 100 0=0 := rfl
  have h25 : sum 100 25=96419362294603 := sum_step h0 (by decide +kernel : part 100 0 25=96419362294603)
  have h50 : sum 100 50=180481593165540 := sum_step h25 (by decide +kernel : part 100 25 25=84062230870937)
  have h75 : sum 100 75=248324935497788 := sum_step h50 (by decide +kernel : part 100 50 25=67843342332248)
  have h100 : sum 100 100=298800999106175 := sum_step h75 (by decide +kernel : part 100 75 25=50476063608387)
  have h125 : sum 100 125=333084033077912 := sum_step h100 (by decide +kernel : part 100 100 25=34283033971737)
  have h150 : sum 100 150=353979613628411 := sum_step h125 (by decide +kernel : part 100 125 25=20895580550499)
  have h175 : sum 100 175=365053944458492 := sum_step h150 (by decide +kernel : part 100 150 25=11074330830081)
  have h200 : sum 100 200=369861227438046 := sum_step h175 (by decide +kernel : part 100 175 25=4807282979554)
  have h225 : sum 100 225=371348882297241 := sum_step h200 (by decide +kernel : part 100 200 25=1487654859195)
  have h250 : sum 100 250=371557968490175 := sum_step h225 (by decide +kernel : part 100 225 25=209086192934)
  have h275 : sum 100 275=371671281791910 := sum_step h250 (by decide +kernel : part 100 250 25=113313301735)
  have h300 : sum 100 300=372078262983435 := sum_step h275 (by decide +kernel : part 100 275 25=406981191525)
  have h325 : sum 100 325=372635897481840 := sum_step h300 (by decide +kernel : part 100 300 25=557634498405)
  have h350 : sum 100 350=373095758664095 := sum_step h325 (by decide +kernel : part 100 325 25=459861182255)
  have h375 : sum 100 375=373320015117467 := sum_step h350 (by decide +kernel : part 100 350 25=224256453372)
  have h400 : sum 100 400=373357688391000 := sum_step h375 (by decide +kernel : part 100 375 25=37673273533)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row101 : strongRow 101=true := by
  have h0 : sum 101 0=0 := rfl
  have h25 : sum 101 25=96908128729991 := sum_step h0 (by decide +kernel : part 101 0 25=96908128729991)
  have h50 : sum 101 50=181387411566510 := sum_step h25 (by decide +kernel : part 101 25 25=84479282836519)
  have h75 : sum 101 75=249532837946677 := sum_step h50 (by decide +kernel : part 101 50 25=68145426380167)
  have h100 : sum 101 100=300156659235658 := sum_step h75 (by decide +kernel : part 101 75 25=50623821288981)
  have h125 : sum 101 125=334494691416040 := sum_step h100 (by decide +kernel : part 101 100 25=34338032180382)
  have h150 : sum 101 150=355351230508906 := sum_step h125 (by decide +kernel : part 101 125 25=20856539092866)
  have h175 : sum 101 175=366359738509271 := sum_step h150 (by decide +kernel : part 101 150 25=11008508000365)
  have h200 : sum 101 200=371107375311138 := sum_step h175 (by decide +kernel : part 101 175 25=4747636801867)
  have h225 : sum 101 225=372551532596250 := sum_step h200 (by decide +kernel : part 101 200 25=1444157285112)
  have h250 : sum 101 250=372746302662604 := sum_step h225 (by decide +kernel : part 101 225 25=194770066354)
  have h275 : sum 101 275=372870507699840 := sum_step h250 (by decide +kernel : part 101 250 25=124205037236)
  have h300 : sum 101 300=373296381295904 := sum_step h275 (by decide +kernel : part 101 275 25=425873596064)
  have h325 : sum 101 325=373869448790231 := sum_step h300 (by decide +kernel : part 101 300 25=573067494327)
  have h350 : sum 101 350=374338001108003 := sum_step h325 (by decide +kernel : part 101 325 25=468552317772)
  have h375 : sum 101 375=374564797343399 := sum_step h350 (by decide +kernel : part 101 350 25=226796235396)
  have h400 : sum 101 400=374602685113565 := sum_step h375 (by decide +kernel : part 101 375 25=37887770166)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows96 : rows 96 6=true := by
  change ((((((true && strongRow 96) && strongRow 97) && strongRow 98) && strongRow 99) && strongRow 100) && strongRow 101) = true
  simp only [row96,row97,row98,row99,row100,row101,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
