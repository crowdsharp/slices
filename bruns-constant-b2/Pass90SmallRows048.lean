import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row48 : strongRow 48=true := by
  have h0 : sum 48 0=0 := rfl
  have h25 : sum 48 25=72985463189475 := sum_step h0 (by decide +kernel : part 48 0 25=72985463189475)
  have h50 : sum 48 50=137501107830542 := sum_step h25 (by decide +kernel : part 48 25 25=64515644641067)
  have h75 : sum 48 75=191572568556761 := sum_step h50 (by decide +kernel : part 48 50 25=54071460726219)
  have h100 : sum 48 100=234469877410328 := sum_step h75 (by decide +kernel : part 48 75 25=42897308853567)
  have h125 : sum 48 125=266550522709095 := sum_step h100 (by decide +kernel : part 48 100 25=32080645298767)
  have h150 : sum 48 150=289007405957338 := sum_step h125 (by decide +kernel : part 48 125 25=22456883248243)
  have h175 : sum 48 175=303557055951129 := sum_step h150 (by decide +kernel : part 48 150 25=14549649993791)
  have h200 : sum 48 200=312134218126859 := sum_step h175 (by decide +kernel : part 48 175 25=8577162175730)
  have h225 : sum 48 225=316604567559130 := sum_step h200 (by decide +kernel : part 48 200 25=4470349432271)
  have h250 : sum 48 250=318562392640813 := sum_step h225 (by decide +kernel : part 48 225 25=1957825081683)
  have h275 : sum 48 275=319210939645009 := sum_step h250 (by decide +kernel : part 48 250 25=648547004196)
  have h300 : sum 48 300=319334108067933 := sum_step h275 (by decide +kernel : part 48 275 25=123168422924)
  have h325 : sum 48 325=319345928076273 := sum_step h300 (by decide +kernel : part 48 300 25=11820008340)
  have h350 : sum 48 350=319392003446744 := sum_step h325 (by decide +kernel : part 48 325 25=46075370471)
  have h375 : sum 48 375=319441386880725 := sum_step h350 (by decide +kernel : part 48 350 25=49383433981)
  have h400 : sum 48 400=319454434769459 := sum_step h375 (by decide +kernel : part 48 375 25=13047888734)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row49 : strongRow 49=true := by
  have h0 : sum 49 0=0 := rfl
  have h25 : sum 49 25=73408067538565 := sum_step h0 (by decide +kernel : part 49 0 25=73408067538565)
  have h50 : sum 49 50=138282058047664 := sum_step h25 (by decide +kernel : part 49 25 25=64873990509099)
  have h75 : sum 49 75=192625691154491 := sum_step h50 (by decide +kernel : part 49 50 25=54343633106827)
  have h100 : sum 49 100=235690136710221 := sum_step h75 (by decide +kernel : part 49 75 25=43064445555730)
  have h125 : sum 49 125=267844372708602 := sum_step h100 (by decide +kernel : part 49 100 25=32154235998381)
  have h150 : sum 49 150=290306132022756 := sum_step h125 (by decide +kernel : part 49 125 25=22461759314154)
  have h175 : sum 49 175=304811712524615 := sum_step h150 (by decide +kernel : part 49 150 25=14505580501859)
  have h200 : sum 49 200=313330126200194 := sum_step h175 (by decide +kernel : part 49 175 25=8518413675579)
  have h225 : sum 49 225=317740811569093 := sum_step h200 (by decide +kernel : part 49 200 25=4410685368899)
  have h250 : sum 49 250=319653396476589 := sum_step h225 (by decide +kernel : part 49 225 25=1912584907496)
  have h275 : sum 49 275=320275693134966 := sum_step h250 (by decide +kernel : part 49 250 25=622296658377)
  have h300 : sum 49 300=320388527916297 := sum_step h275 (by decide +kernel : part 49 275 25=112834781331)
  have h325 : sum 49 325=320401327605901 := sum_step h300 (by decide +kernel : part 49 300 25=12799689604)
  have h350 : sum 49 350=320451943260340 := sum_step h325 (by decide +kernel : part 49 325 25=50615654439)
  have h375 : sum 49 375=320504110976292 := sum_step h350 (by decide +kernel : part 49 350 25=52167715952)
  have h400 : sum 49 400=320517698596244 := sum_step h375 (by decide +kernel : part 49 375 25=13587619952)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row50 : strongRow 50=true := by
  have h0 : sum 50 0=0 := rfl
  have h25 : sum 50 25=73827087901982 := sum_step h0 (by decide +kernel : part 50 0 25=73827087901982)
  have h50 : sum 50 50=139059078828671 := sum_step h25 (by decide +kernel : part 50 25 25=65231990926689)
  have h75 : sum 50 75=193664531602317 := sum_step h50 (by decide +kernel : part 50 50 25=54605452773646)
  have h100 : sum 50 100=236891355998247 := sum_step h75 (by decide +kernel : part 50 75 25=43226824395930)
  have h125 : sum 50 125=269113984816441 := sum_step h100 (by decide +kernel : part 50 100 25=32222628818194)
  have h150 : sum 50 150=291568208427151 := sum_step h125 (by decide +kernel : part 50 125 25=22454223610710)
  have h175 : sum 50 175=306028072707412 := sum_step h150 (by decide +kernel : part 50 150 25=14459864280261)
  have h200 : sum 50 200=314477995026680 := sum_step h175 (by decide +kernel : part 50 175 25=8449922319268)
  have h225 : sum 50 225=318826103511442 := sum_step h200 (by decide +kernel : part 50 200 25=4348108484762)
  have h250 : sum 50 250=320692804667076 := sum_step h225 (by decide +kernel : part 50 225 25=1866701155634)
  have h275 : sum 50 275=321288455998191 := sum_step h250 (by decide +kernel : part 50 250 25=595651331115)
  have h300 : sum 50 300=321391177137733 := sum_step h275 (by decide +kernel : part 50 275 25=102721139542)
  have h325 : sum 50 325=321405470644211 := sum_step h300 (by decide +kernel : part 50 300 25=14293506478)
  have h350 : sum 50 350=321460849408112 := sum_step h325 (by decide +kernel : part 50 325 25=55378763901)
  have h375 : sum 50 375=321515998072812 := sum_step h350 (by decide +kernel : part 50 350 25=55148664700)
  have h400 : sum 50 400=321530127700643 := sum_step h375 (by decide +kernel : part 50 375 25=14129627831)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row51 : strongRow 51=true := by
  have h0 : sum 51 0=0 := rfl
  have h25 : sum 51 25=74253937822026 := sum_step h0 (by decide +kernel : part 51 0 25=74253937822026)
  have h50 : sum 51 50=139851379273906 := sum_step h25 (by decide +kernel : part 51 25 25=65597441451880)
  have h75 : sum 51 75=194725978506255 := sum_step h50 (by decide +kernel : part 51 50 25=54874599232349)
  have h100 : sum 51 100=238122688092402 := sum_step h75 (by decide +kernel : part 51 75 25=43396709586147)
  have h125 : sum 51 125=270420865712697 := sum_step h100 (by decide +kernel : part 51 100 25=32298177620295)
  have h150 : sum 51 150=292881315207768 := sum_step h125 (by decide +kernel : part 51 125 25=22460449495071)
  have h175 : sum 51 175=307300424017845 := sum_step h150 (by decide +kernel : part 51 150 25=14419108810077)
  have h200 : sum 51 200=315692126564924 := sum_step h175 (by decide +kernel : part 51 175 25=8391702547079)
  have h225 : sum 51 225=319981304942412 := sum_step h200 (by decide +kernel : part 51 200 25=4289178377488)
  have h250 : sum 51 250=321802842242116 := sum_step h225 (by decide +kernel : part 51 225 25=1821537299704)
  have h275 : sum 51 275=322373637214043 := sum_step h250 (by decide +kernel : part 51 250 25=570794971927)
  have h300 : sum 51 300=322467188000913 := sum_step h275 (by decide +kernel : part 51 275 25=93550786870)
  have h325 : sum 51 325=322483508973327 := sum_step h300 (by decide +kernel : part 51 300 25=16320972414)
  have h350 : sum 51 350=322543695870597 := sum_step h325 (by decide +kernel : part 51 325 25=60186897270)
  have h375 : sum 51 375=322601768414451 := sum_step h350 (by decide +kernel : part 51 350 25=58072543854)
  have h400 : sum 51 400=322616432892038 := sum_step h375 (by decide +kernel : part 51 375 25=14664477587)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row52 : strongRow 52=true := by
  have h0 : sum 52 0=0 := rfl
  have h25 : sum 52 25=74677505601465 := sum_step h0 (by decide +kernel : part 52 0 25=74677505601465)
  have h50 : sum 52 50=140630038548665 := sum_step h25 (by decide +kernel : part 52 25 25=65952532947200)
  have h75 : sum 52 75=195773356860895 := sum_step h50 (by decide +kernel : part 52 50 25=55143318312230)
  have h100 : sum 52 100=239326881596275 := sum_step h75 (by decide +kernel : part 52 75 25=43553524735380)
  have h125 : sum 52 125=271695097275670 := sum_step h100 (by decide +kernel : part 52 100 25=32368215679395)
  have h150 : sum 52 150=294145380767641 := sum_step h125 (by decide +kernel : part 52 125 25=22450283491971)
  have h175 : sum 52 175=308517245174687 := sum_step h150 (by decide +kernel : part 52 150 25=14371864407046)
  have h200 : sum 52 200=316839597661326 := sum_step h175 (by decide +kernel : part 52 175 25=8322352486639)
  have h225 : sum 52 225=321068724905583 := sum_step h200 (by decide +kernel : part 52 200 25=4229127244257)
  have h250 : sum 52 250=322844804433176 := sum_step h225 (by decide +kernel : part 52 225 25=1776079527593)
  have h275 : sum 52 275=323389772297093 := sum_step h250 (by decide +kernel : part 52 250 25=544967863917)
  have h300 : sum 52 300=323474076471197 := sum_step h275 (by decide +kernel : part 52 275 25=84304174104)
  have h325 : sum 52 325=323492993891702 := sum_step h300 (by decide +kernel : part 52 300 25=18917420505)
  have h350 : sum 52 350=323558437919110 := sum_step h325 (by decide +kernel : part 52 325 25=65444027408)
  have h375 : sum 52 375=323619528668501 := sum_step h350 (by decide +kernel : part 52 350 25=61090749391)
  have h400 : sum 52 400=323634753803400 := sum_step h375 (by decide +kernel : part 52 375 25=15225134899)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row53 : strongRow 53=true := by
  have h0 : sum 53 0=0 := rfl
  have h25 : sum 53 25=75103986645782 := sum_step h0 (by decide +kernel : part 53 0 25=75103986645782)
  have h50 : sum 53 50=141425377306297 := sum_step h25 (by decide +kernel : part 53 25 25=66321390660515)
  have h75 : sum 53 75=196837984889639 := sum_step h50 (by decide +kernel : part 53 50 25=55412607583342)
  have h100 : sum 53 100=240560094785353 := sum_step h75 (by decide +kernel : part 53 75 25=43722109895714)
  have h125 : sum 53 125=272997464515158 := sum_step h100 (by decide +kernel : part 53 100 25=32437369729805)
  have h150 : sum 53 150=295451348506326 := sum_step h125 (by decide +kernel : part 53 125 25=22453883991168)
  have h175 : sum 53 175=309777759292403 := sum_step h150 (by decide +kernel : part 53 150 25=14326410786077)
  have h200 : sum 53 200=318040772890096 := sum_step h175 (by decide +kernel : part 53 175 25=8263013597693)
  have h225 : sum 53 225=322209489250579 := sum_step h200 (by decide +kernel : part 53 200 25=4168716360483)
  have h250 : sum 53 250=323942017415993 := sum_step h225 (by decide +kernel : part 53 225 25=1732528165414)
  have h275 : sum 53 275=324462378490082 := sum_step h250 (by decide +kernel : part 53 250 25=520361074089)
  have h300 : sum 53 300=324538646697744 := sum_step h275 (by decide +kernel : part 53 275 25=76268207662)
  have h325 : sum 53 325=324560641496808 := sum_step h300 (by decide +kernel : part 53 300 25=21994799064)
  have h350 : sum 53 350=324631289608068 := sum_step h325 (by decide +kernel : part 53 325 25=70648111260)
  have h375 : sum 53 375=324695459762264 := sum_step h350 (by decide +kernel : part 53 350 25=64170154196)
  have h400 : sum 53 400=324711232834724 := sum_step h375 (by decide +kernel : part 53 375 25=15773072460)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows48 : rows 48 6=true := by
  change ((((((true && strongRow 48) && strongRow 49) && strongRow 50) && strongRow 51) && strongRow 52) && strongRow 53) = true
  simp only [row48,row49,row50,row51,row52,row53,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
