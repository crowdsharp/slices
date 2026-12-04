import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row12 : strongRow 12=true := by
  have h0 : sum 12 0=0 := rfl
  have h25 : sum 12 25=58603108736358 := sum_step h0 (by decide +kernel : part 12 0 25=58603108736358)
  have h50 : sum 12 50=110684416720148 := sum_step h25 (by decide +kernel : part 12 25 25=52081307983790)
  have h75 : sum 12 75=155188315273457 := sum_step h50 (by decide +kernel : part 12 50 25=44503898553309)
  have h100 : sum 12 100=191714284769529 := sum_step h75 (by decide +kernel : part 12 75 25=36525969496072)
  have h125 : sum 12 125=220437507756474 := sum_step h100 (by decide +kernel : part 12 100 25=28723222986945)
  have h150 : sum 12 150=241992989677666 := sum_step h125 (by decide +kernel : part 12 125 25=21555481921192)
  have h175 : sum 12 175=257338911155262 := sum_step h150 (by decide +kernel : part 12 150 25=15345921477596)
  have h200 : sum 12 200=267614144951503 := sum_step h175 (by decide +kernel : part 12 175 25=10275233796241)
  have h225 : sum 12 225=274004031016573 := sum_step h200 (by decide +kernel : part 12 200 25=6389886065070)
  have h250 : sum 12 250=277625789165617 := sum_step h225 (by decide +kernel : part 12 225 25=3621758149044)
  have h275 : sum 12 275=279442337385850 := sum_step h250 (by decide +kernel : part 12 250 25=1816548220233)
  have h300 : sum 12 300=280209501290921 := sum_step h275 (by decide +kernel : part 12 275 25=767163905071)
  have h325 : sum 12 325=280458040637817 := sum_step h300 (by decide +kernel : part 12 300 25=248539346896)
  have h350 : sum 12 350=280508230833607 := sum_step h325 (by decide +kernel : part 12 325 25=50190195790)
  have h375 : sum 12 375=280511615659984 := sum_step h350 (by decide +kernel : part 12 350 25=3384826377)
  have h400 : sum 12 400=280512018032497 := sum_step h375 (by decide +kernel : part 12 375 25=402372513)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row13 : strongRow 13=true := by
  have h0 : sum 13 0=0 := rfl
  have h25 : sum 13 25=58982979490369 := sum_step h0 (by decide +kernel : part 13 0 25=58982979490369)
  have h50 : sum 13 50=111399688758120 := sum_step h25 (by decide +kernel : part 13 25 25=52416709267751)
  have h75 : sum 13 75=156171516356382 := sum_step h50 (by decide +kernel : part 13 50 25=44771827598262)
  have h100 : sum 13 100=192888370400083 := sum_step h75 (by decide +kernel : part 13 75 25=36716854043701)
  have h125 : sum 13 125=221727229649465 := sum_step h100 (by decide +kernel : part 13 100 25=28838859249382)
  have h150 : sum 13 150=243336363016740 := sum_step h125 (by decide +kernel : part 13 125 25=21609133367275)
  have h175 : sum 13 175=258686858195352 := sum_step h150 (by decide +kernel : part 13 150 25=15350495178612)
  have h200 : sum 13 200=268933733595182 := sum_step h175 (by decide +kernel : part 13 175 25=10246875399830)
  have h225 : sum 13 225=275284349974598 := sum_step h200 (by decide +kernel : part 13 200 25=6350616379416)
  have h250 : sum 13 250=278864494130387 := sum_step h225 (by decide +kernel : part 13 225 25=3580144155789)
  have h275 : sum 13 275=280647131029623 := sum_step h250 (by decide +kernel : part 13 250 25=1782636899236)
  have h300 : sum 13 300=281392058759359 := sum_step h275 (by decide +kernel : part 13 275 25=744927729736)
  have h325 : sum 13 325=281628972970287 := sum_step h300 (by decide +kernel : part 13 300 25=236914210928)
  have h350 : sum 13 350=281674952341096 := sum_step h325 (by decide +kernel : part 13 325 25=45979370809)
  have h375 : sum 13 375=281677736771536 := sum_step h350 (by decide +kernel : part 13 350 25=2784430440)
  have h400 : sum 13 400=281678251077872 := sum_step h375 (by decide +kernel : part 13 375 25=514306336)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row14 : strongRow 14=true := by
  have h0 : sum 14 0=0 := rfl
  have h25 : sum 14 25=59363294026442 := sum_step h0 (by decide +kernel : part 14 0 25=59363294026442)
  have h50 : sum 14 50=112111685383140 := sum_step h25 (by decide +kernel : part 14 25 25=52748391356698)
  have h75 : sum 14 75=157144864402315 := sum_step h50 (by decide +kernel : part 14 50 25=45033179019175)
  have h100 : sum 14 100=194047013233246 := sum_step h75 (by decide +kernel : part 14 75 25=36902148830931)
  have h125 : sum 14 125=222995106768144 := sum_step h100 (by decide +kernel : part 14 100 25=28948093534898)
  have h150 : sum 14 150=244648741094691 := sum_step h125 (by decide +kernel : part 14 125 25=21653634326547)
  have h175 : sum 14 175=259995597069004 := sum_step h150 (by decide +kernel : part 14 150 25=15346855974313)
  have h200 : sum 14 200=270211245753351 := sum_step h175 (by decide +kernel : part 14 175 25=10215648684347)
  have h225 : sum 14 225=276516040334966 := sum_step h200 (by decide +kernel : part 14 200 25=6304794581615)
  have h250 : sum 14 250=280052083805381 := sum_step h225 (by decide +kernel : part 14 225 25=3536043470415)
  have h275 : sum 14 275=281799551142732 := sum_step h250 (by decide +kernel : part 14 250 25=1747467337351)
  have h300 : sum 14 300=282521358280834 := sum_step h275 (by decide +kernel : part 14 275 25=721807138102)
  have h325 : sum 14 325=282746377224436 := sum_step h300 (by decide +kernel : part 14 300 25=225018943602)
  have h350 : sum 14 350=282788261708503 := sum_step h325 (by decide +kernel : part 14 325 25=41884484067)
  have h375 : sum 14 375=282790537140687 := sum_step h350 (by decide +kernel : part 14 350 25=2275432184)
  have h400 : sum 14 400=282791183532081 := sum_step h375 (by decide +kernel : part 14 375 25=646391394)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row15 : strongRow 15=true := by
  have h0 : sum 15 0=0 := rfl
  have h25 : sum 15 25=59743540119727 := sum_step h0 (by decide +kernel : part 15 0 25=59743540119727)
  have h50 : sum 15 50=112823694128208 := sum_step h25 (by decide +kernel : part 15 25 25=53080154008481)
  have h75 : sum 15 75=158120879019435 := sum_step h50 (by decide +kernel : part 15 50 25=45297184891227)
  have h100 : sum 15 100=195205155013458 := sum_step h75 (by decide +kernel : part 15 75 25=37084275994023)
  have h125 : sum 15 125=224261585967956 := sum_step h100 (by decide +kernel : part 15 100 25=29056430954498)
  have h150 : sum 15 150=245955842311747 := sum_step h125 (by decide +kernel : part 15 125 25=21694256343791)
  have h175 : sum 15 175=261298087948789 := sum_step h150 (by decide +kernel : part 15 150 25=15342245637042)
  have h200 : sum 15 200=271479567082467 := sum_step h175 (by decide +kernel : part 15 175 25=10181479133678)
  have h225 : sum 15 225=277738173092407 := sum_step h200 (by decide +kernel : part 15 200 25=6258606009940)
  have h250 : sum 15 250=281230069749526 := sum_step h225 (by decide +kernel : part 15 225 25=3491896657119)
  have h275 : sum 15 275=282942245896152 := sum_step h250 (by decide +kernel : part 15 250 25=1712176146626)
  have h300 : sum 15 300=283641076866379 := sum_step h275 (by decide +kernel : part 15 275 25=698830970227)
  have h325 : sum 15 325=283854392851837 := sum_step h300 (by decide +kernel : part 15 300 25=213315985458)
  have h350 : sum 15 350=283892289239266 := sum_step h325 (by decide +kernel : part 15 325 25=37896387429)
  have h375 : sum 15 375=283894175977905 := sum_step h350 (by decide +kernel : part 15 350 25=1886738639)
  have h400 : sum 15 400=283894969522254 := sum_step h375 (by decide +kernel : part 15 375 25=793544349)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row16 : strongRow 16=true := by
  have h0 : sum 16 0=0 := rfl
  have h25 : sum 16 25=60126603116809 := sum_step h0 (by decide +kernel : part 16 0 25=60126603116809)
  have h50 : sum 16 50=113540153926721 := sum_step h25 (by decide +kernel : part 16 25 25=53413550809912)
  have h75 : sum 16 75=159101590855089 := sum_step h50 (by decide +kernel : part 16 50 25=45561436928368)
  have h100 : sum 16 100=196370385350305 := sum_step h75 (by decide +kernel : part 16 75 25=37268794495216)
  have h125 : sum 16 125=225534254457902 := sum_step h100 (by decide +kernel : part 16 100 25=29163869107597)
  have h150 : sum 16 150=247270662252922 := sum_step h125 (by decide +kernel : part 16 125 25=21736407795020)
  have h175 : sum 16 175=262609306932381 := sum_step h150 (by decide +kernel : part 16 150 25=15338644679459)
  have h200 : sum 16 200=272757375801840 := sum_step h175 (by decide +kernel : part 16 175 25=10148068869459)
  have h225 : sum 16 225=278970069323445 := sum_step h200 (by decide +kernel : part 16 200 25=6212693521605)
  have h250 : sum 16 250=282416420835751 := sum_step h225 (by decide +kernel : part 16 225 25=3446351512306)
  have h275 : sum 16 275=284094082428755 := sum_step h250 (by decide +kernel : part 16 250 25=1677661593004)
  have h300 : sum 16 300=284770238929815 := sum_step h275 (by decide +kernel : part 16 275 25=676156501060)
  have h325 : sum 16 325=284972329680987 := sum_step h300 (by decide +kernel : part 16 300 25=202090751172)
  have h350 : sum 16 350=285006479083657 := sum_step h325 (by decide +kernel : part 16 325 25=34149402670)
  have h375 : sum 16 375=285008109221009 := sum_step h350 (by decide +kernel : part 16 350 25=1630137352)
  have h400 : sum 16 400=285009065162043 := sum_step h375 (by decide +kernel : part 16 375 25=955941034)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row17 : strongRow 17=true := by
  have h0 : sum 17 0=0 := rfl
  have h25 : sum 17 25=60509745414040 := sum_step h0 (by decide +kernel : part 17 0 25=60509745414040)
  have h50 : sum 17 50=114260785812771 := sum_step h25 (by decide +kernel : part 17 25 25=53751040398731)
  have h75 : sum 17 75=160086938467569 := sum_step h50 (by decide +kernel : part 17 50 25=45826152654798)
  have h100 : sum 17 100=197539861725141 := sum_step h75 (by decide +kernel : part 17 75 25=37452923257572)
  have h125 : sum 17 125=226810260750074 := sum_step h100 (by decide +kernel : part 17 100 25=29270399024933)
  have h150 : sum 17 150=248592978572292 := sum_step h125 (by decide +kernel : part 17 125 25=21782717822218)
  have h175 : sum 17 175=263922108967961 := sum_step h150 (by decide +kernel : part 17 150 25=15329130395669)
  have h200 : sum 17 200=274036161100389 := sum_step h175 (by decide +kernel : part 17 175 25=10114052132428)
  have h225 : sum 17 225=280204184669549 := sum_step h200 (by decide +kernel : part 17 200 25=6168023569160)
  have h250 : sum 17 250=283606688692016 := sum_step h225 (by decide +kernel : part 17 225 25=3402504022467)
  have h275 : sum 17 275=285249050084496 := sum_step h250 (by decide +kernel : part 17 250 25=1642361392480)
  have h300 : sum 17 300=285902984135883 := sum_step h275 (by decide +kernel : part 17 275 25=653934051387)
  have h325 : sum 17 325=286094115048313 := sum_step h300 (by decide +kernel : part 17 300 25=191130912430)
  have h350 : sum 17 350=286124725661319 := sum_step h325 (by decide +kernel : part 17 325 25=30610613006)
  have h375 : sum 17 375=286126203700137 := sum_step h350 (by decide +kernel : part 17 350 25=1478038818)
  have h400 : sum 17 400=286127334462097 := sum_step h375 (by decide +kernel : part 17 375 25=1130761960)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows12 : rows 12 6=true := by
  change ((((((true && strongRow 12) && strongRow 13) && strongRow 14) && strongRow 15) && strongRow 16) && strongRow 17) = true
  simp only [row12,row13,row14,row15,row16,row17,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
