import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row144 : strongRow 144=true := by
  have h0 : sum 144 0=0 := rfl
  have h25 : sum 144 25=118677576638833 := sum_step h0 (by decide +kernel : part 144 0 25=118677576638833)
  have h50 : sum 144 50=220509612899274 := sum_step h25 (by decide +kernel : part 144 25 25=101832036260441)
  have h75 : sum 144 75=299492044549366 := sum_step h50 (by decide +kernel : part 144 50 25=78982431650092)
  have h100 : sum 144 100=354397066719095 := sum_step h75 (by decide +kernel : part 144 75 25=54905022169729)
  have h125 : sum 144 125=387932248922772 := sum_step h100 (by decide +kernel : part 144 100 25=33535182203677)
  have h150 : sum 144 150=405303064145682 := sum_step h125 (by decide +kernel : part 144 125 25=17370815222910)
  have h175 : sum 144 175=412354448016635 := sum_step h150 (by decide +kernel : part 144 150 25=7051383870953)
  have h200 : sum 144 200=414187935467939 := sum_step h175 (by decide +kernel : part 144 175 25=1833487451304)
  have h225 : sum 144 225=414347598098089 := sum_step h200 (by decide +kernel : part 144 200 25=159662630150)
  have h250 : sum 144 250=414862325195475 := sum_step h225 (by decide +kernel : part 144 225 25=514727097386)
  have h275 : sum 144 275=416099595364616 := sum_step h250 (by decide +kernel : part 144 250 25=1237270169141)
  have h300 : sum 144 300=417623250374255 := sum_step h275 (by decide +kernel : part 144 275 25=1523655009639)
  have h325 : sum 144 325=418893589487512 := sum_step h300 (by decide +kernel : part 144 300 25=1270339113257)
  have h350 : sum 144 350=419633230647649 := sum_step h325 (by decide +kernel : part 144 325 25=739641160137)
  have h375 : sum 144 375=419898705456919 := sum_step h350 (by decide +kernel : part 144 350 25=265474809270)
  have h400 : sum 144 400=419932068904117 := sum_step h375 (by decide +kernel : part 144 375 25=33363447198)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row145 : strongRow 145=true := by
  have h0 : sum 145 0=0 := rfl
  have h25 : sum 145 25=119206984612829 := sum_step h0 (by decide +kernel : part 145 0 25=119206984612829)
  have h50 : sum 145 50=221461971194095 := sum_step h25 (by decide +kernel : part 145 25 25=102254986581266)
  have h75 : sum 145 75=300674815263379 := sum_step h50 (by decide +kernel : part 145 50 25=79212844069284)
  have h100 : sum 145 100=355640523152339 := sum_step h75 (by decide +kernel : part 145 75 25=54965707888960)
  have h125 : sum 145 125=389144388049859 := sum_step h100 (by decide +kernel : part 145 100 25=33503864897520)
  have h150 : sum 145 150=406415459093939 := sum_step h125 (by decide +kernel : part 145 125 25=17271071044080)
  have h175 : sum 145 175=413373825206763 := sum_step h150 (by decide +kernel : part 145 150 25=6958366112824)
  have h200 : sum 145 200=415148133776173 := sum_step h175 (by decide +kernel : part 145 175 25=1774308569410)
  have h225 : sum 145 225=415301385836934 := sum_step h200 (by decide +kernel : part 145 200 25=153252060761)
  have h250 : sum 145 250=415845475423591 := sum_step h225 (by decide +kernel : part 145 225 25=544089586657)
  have h275 : sum 145 275=417119252944250 := sum_step h250 (by decide +kernel : part 145 250 25=1273777520659)
  have h300 : sum 145 300=418670725695213 := sum_step h275 (by decide +kernel : part 145 275 25=1551472750963)
  have h325 : sum 145 325=419953314929899 := sum_step h300 (by decide +kernel : part 145 300 25=1282589234686)
  have h350 : sum 145 350=420695210190814 := sum_step h325 (by decide +kernel : part 145 325 25=741895260915)
  have h375 : sum 145 375=420959546663489 := sum_step h350 (by decide +kernel : part 145 350 25=264336472675)
  have h400 : sum 145 400=420992508618754 := sum_step h375 (by decide +kernel : part 145 375 25=32961955265)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row146 : strongRow 146=true := by
  have h0 : sum 146 0=0 := rfl
  have h25 : sum 146 25=119744654482254 := sum_step h0 (by decide +kernel : part 146 0 25=119744654482254)
  have h50 : sum 146 50=222406121477858 := sum_step h25 (by decide +kernel : part 146 25 25=102661466995604)
  have h75 : sum 146 75=301869999829176 := sum_step h50 (by decide +kernel : part 146 50 25=79463878351318)
  have h100 : sum 146 100=356910147256104 := sum_step h75 (by decide +kernel : part 146 75 25=55040147426928)
  have h125 : sum 146 125=390368632511702 := sum_step h100 (by decide +kernel : part 146 100 25=33458485255598)
  have h150 : sum 146 150=407549201843148 := sum_step h125 (by decide +kernel : part 146 125 25=17180569331446)
  have h175 : sum 146 175=414412622236180 := sum_step h150 (by decide +kernel : part 146 150 25=6863420393032)
  have h200 : sum 146 200=416134735239283 := sum_step h175 (by decide +kernel : part 146 175 25=1722113003103)
  have h225 : sum 146 225=416281075693267 := sum_step h200 (by decide +kernel : part 146 200 25=146340453984)
  have h250 : sum 146 250=416854665779290 := sum_step h225 (by decide +kernel : part 146 225 25=573590086023)
  have h275 : sum 146 275=418165243856863 := sum_step h250 (by decide +kernel : part 146 250 25=1310578077573)
  have h300 : sum 146 300=419743461329223 := sum_step h275 (by decide +kernel : part 146 275 25=1578217472360)
  have h325 : sum 146 325=421038310149879 := sum_step h300 (by decide +kernel : part 146 300 25=1294848820656)
  have h350 : sum 146 350=421782211894266 := sum_step h325 (by decide +kernel : part 146 325 25=743901744387)
  have h375 : sum 146 375=422045358916147 := sum_step h350 (by decide +kernel : part 146 350 25=263147021881)
  have h400 : sum 146 400=422077898151980 := sum_step h375 (by decide +kernel : part 146 375 25=32539235833)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row147 : strongRow 147=true := by
  have h0 : sum 147 0=0 := rfl
  have h25 : sum 147 25=120276065840174 := sum_step h0 (by decide +kernel : part 147 0 25=120276065840174)
  have h50 : sum 147 50=223355224981661 := sum_step h25 (by decide +kernel : part 147 25 25=103079159141487)
  have h75 : sum 147 75=303063007635539 := sum_step h50 (by decide +kernel : part 147 50 25=79707782653878)
  have h100 : sum 147 100=358176217248736 := sum_step h75 (by decide +kernel : part 147 75 25=55113209613197)
  have h125 : sum 147 125=391592263088514 := sum_step h100 (by decide +kernel : part 147 100 25=33416045839778)
  have h150 : sum 147 150=408670356299968 := sum_step h125 (by decide +kernel : part 147 125 25=17078093211454)
  have h175 : sum 147 175=415436774206277 := sum_step h150 (by decide +kernel : part 147 150 25=6766417906309)
  have h200 : sum 147 200=417105832738819 := sum_step h175 (by decide +kernel : part 147 175 25=1669058532542)
  have h225 : sum 147 225=417248139319872 := sum_step h200 (by decide +kernel : part 147 200 25=142306581053)
  have h250 : sum 147 250=417851912074596 := sum_step h225 (by decide +kernel : part 147 225 25=603772754724)
  have h275 : sum 147 275=419199233772533 := sum_step h250 (by decide +kernel : part 147 250 25=1347321697937)
  have h300 : sum 147 300=420804686605196 := sum_step h275 (by decide +kernel : part 147 275 25=1605452832663)
  have h325 : sum 147 325=422111726728985 := sum_step h300 (by decide +kernel : part 147 300 25=1307040123789)
  have h350 : sum 147 350=422857431957404 := sum_step h325 (by decide +kernel : part 147 325 25=745705228419)
  have h375 : sum 147 375=423119280065240 := sum_step h350 (by decide +kernel : part 147 350 25=261848107836)
  have h400 : sum 147 400=423151407035559 := sum_step h375 (by decide +kernel : part 147 375 25=32126970319)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row148 : strongRow 148=true := by
  have h0 : sum 148 0=0 := rfl
  have h25 : sum 148 25=120806361950440 := sum_step h0 (by decide +kernel : part 148 0 25=120806361950440)
  have h50 : sum 148 50=224304396564225 := sum_step h25 (by decide +kernel : part 148 25 25=103498034613785)
  have h75 : sum 148 75=304232782126955 := sum_step h50 (by decide +kernel : part 148 50 25=79928385562730)
  have h100 : sum 148 100=359417775596085 := sum_step h75 (by decide +kernel : part 148 75 25=55184993469130)
  have h125 : sum 148 125=392764456820667 := sum_step h100 (by decide +kernel : part 148 100 25=33346681224582)
  have h150 : sum 148 150=409741553731184 := sum_step h125 (by decide +kernel : part 148 125 25=16977096910517)
  have h175 : sum 148 175=416410921927757 := sum_step h150 (by decide +kernel : part 148 150 25=6669368196573)
  have h200 : sum 148 200=418027247091373 := sum_step h175 (by decide +kernel : part 148 175 25=1616325163616)
  have h225 : sum 148 225=418165241452322 := sum_step h200 (by decide +kernel : part 148 200 25=137994360949)
  have h250 : sum 148 250=418800315515533 := sum_step h225 (by decide +kernel : part 148 225 25=635074063211)
  have h275 : sum 148 275=420186433941792 := sum_step h250 (by decide +kernel : part 148 250 25=1386118426259)
  have h300 : sum 148 300=421818407333867 := sum_step h275 (by decide +kernel : part 148 275 25=1631973392075)
  have h325 : sum 148 325=423137508643554 := sum_step h300 (by decide +kernel : part 148 300 25=1319101309687)
  have h350 : sum 148 350=423884826103191 := sum_step h325 (by decide +kernel : part 148 325 25=747317459637)
  have h375 : sum 148 375=424145254883318 := sum_step h350 (by decide +kernel : part 148 350 25=260428780127)
  have h400 : sum 148 400=424176945199555 := sum_step h375 (by decide +kernel : part 148 375 25=31690316237)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row149 : strongRow 149=true := by
  have h0 : sum 149 0=0 := rfl
  have h25 : sum 149 25=121344486293566 := sum_step h0 (by decide +kernel : part 149 0 25=121344486293566)
  have h50 : sum 149 50=225254524500475 := sum_step h25 (by decide +kernel : part 149 25 25=103910038206909)
  have h75 : sum 149 75=305448287618684 := sum_step h50 (by decide +kernel : part 149 50 25=80193763118209)
  have h100 : sum 149 100=360696444128579 := sum_step h75 (by decide +kernel : part 149 75 25=55248156509895)
  have h125 : sum 149 125=394012948587758 := sum_step h100 (by decide +kernel : part 149 100 25=33316504459179)
  have h150 : sum 149 150=410887408035095 := sum_step h125 (by decide +kernel : part 149 125 25=16874459447337)
  have h175 : sum 149 175=417469684882351 := sum_step h150 (by decide +kernel : part 149 150 25=6582276847256)
  have h200 : sum 149 200=419033839614093 := sum_step h175 (by decide +kernel : part 149 175 25=1564154731742)
  have h225 : sum 149 225=419170175853039 := sum_step h200 (by decide +kernel : part 149 200 25=136336238946)
  have h250 : sum 149 250=419837387358309 := sum_step h225 (by decide +kernel : part 149 225 25=667211505270)
  have h275 : sum 149 275=421260199460786 := sum_step h250 (by decide +kernel : part 149 250 25=1422812102477)
  have h300 : sum 149 300=422918911534308 := sum_step h275 (by decide +kernel : part 149 275 25=1658712073522)
  have h325 : sum 149 325=424249082328652 := sum_step h300 (by decide +kernel : part 149 300 25=1330170794344)
  have h350 : sum 149 350=424997738419786 := sum_step h325 (by decide +kernel : part 149 325 25=748656091134)
  have h375 : sum 149 375=425256732250179 := sum_step h350 (by decide +kernel : part 149 350 25=258993830393)
  have h400 : sum 149 400=425287981500340 := sum_step h375 (by decide +kernel : part 149 375 25=31249250161)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows144 : rows 144 6=true := by
  change ((((((true && strongRow 144) && strongRow 145) && strongRow 146) && strongRow 147) && strongRow 148) && strongRow 149) = true
  simp only [row144,row145,row146,row147,row148,row149,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
