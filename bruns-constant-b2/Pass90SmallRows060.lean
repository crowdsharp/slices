import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row60 : strongRow 60=true := by
  have h0 : sum 60 0=0 := rfl
  have h25 : sum 60 25=78105255822408 := sum_step h0 (by decide +kernel : part 60 0 25=78105255822408)
  have h50 : sum 60 50=146945385573357 := sum_step h25 (by decide +kernel : part 60 25 25=68840129750949)
  have h75 : sum 60 75=204181912597766 := sum_step h50 (by decide +kernel : part 60 50 25=57236527024409)
  have h100 : sum 60 100=248977712416115 := sum_step h75 (by decide +kernel : part 60 75 25=44795799818349)
  have h125 : sum 60 125=281813649121391 := sum_step h100 (by decide +kernel : part 60 100 25=32835936705276)
  have h150 : sum 60 150=304162061691277 := sum_step h125 (by decide +kernel : part 60 125 25=22348412569886)
  have h175 : sum 60 175=318088923310597 := sum_step h150 (by decide +kernel : part 60 150 25=13926861619320)
  have h200 : sum 60 200=325855799436180 := sum_step h175 (by decide +kernel : part 60 175 25=7766876125583)
  have h225 : sum 60 225=329581303693535 := sum_step h200 (by decide +kernel : part 60 200 25=3725504257355)
  have h250 : sum 60 250=331003363655226 := sum_step h225 (by decide +kernel : part 60 225 25=1422059961691)
  have h275 : sum 60 275=331361573446899 := sum_step h250 (by decide +kernel : part 60 250 25=358209791673)
  have h300 : sum 60 300=331393942599937 := sum_step h275 (by decide +kernel : part 60 275 25=32369153038)
  have h325 : sum 60 325=331451653481072 := sum_step h300 (by decide +kernel : part 60 300 25=57710881135)
  have h350 : sum 60 350=331565575939849 := sum_step h325 (by decide +kernel : part 60 325 25=113922458777)
  have h375 : sum 60 375=331652971600632 := sum_step h350 (by decide +kernel : part 60 350 25=87395660783)
  have h400 : sum 60 400=331672734041120 := sum_step h375 (by decide +kernel : part 60 375 25=19762440488)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row61 : strongRow 61=true := by
  have h0 : sum 61 0=0 := rfl
  have h25 : sum 61 25=78545528952257 := sum_step h0 (by decide +kernel : part 61 0 25=78545528952257)
  have h50 : sum 61 50=147786410340629 := sum_step h25 (by decide +kernel : part 61 25 25=69240881388372)
  have h75 : sum 61 75=205366993416391 := sum_step h50 (by decide +kernel : part 61 50 25=57580583075762)
  have h100 : sum 61 100=250351840527163 := sum_step h75 (by decide +kernel : part 61 75 25=44984847110772)
  have h125 : sum 61 125=283290676883745 := sum_step h100 (by decide +kernel : part 61 100 25=32938836356582)
  have h150 : sum 61 150=305693855921789 := sum_step h125 (by decide +kernel : part 61 125 25=22403179038044)
  have h175 : sum 61 175=319599831113290 := sum_step h150 (by decide +kernel : part 61 150 25=13905975191501)
  have h200 : sum 61 200=327315938846646 := sum_step h175 (by decide +kernel : part 61 175 25=7716107733356)
  have h225 : sum 61 225=331003009198332 := sum_step h200 (by decide +kernel : part 61 200 25=3687070351686)
  have h250 : sum 61 250=332395537814421 := sum_step h225 (by decide +kernel : part 61 225 25=1392528616089)
  have h275 : sum 61 275=332735363395332 := sum_step h250 (by decide +kernel : part 61 250 25=339825580911)
  have h300 : sum 61 300=332764868798307 := sum_step h275 (by decide +kernel : part 61 275 25=29505402975)
  have h325 : sum 61 325=332827863426087 := sum_step h300 (by decide +kernel : part 61 300 25=62994627780)
  have h350 : sum 61 350=332948213492790 := sum_step h325 (by decide +kernel : part 61 325 25=120350066703)
  have h375 : sum 61 375=333038647016307 := sum_step h350 (by decide +kernel : part 61 350 25=90433523517)
  have h400 : sum 61 400=333058883390650 := sum_step h375 (by decide +kernel : part 61 375 25=20236374343)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row62 : strongRow 62=true := by
  have h0 : sum 62 0=0 := rfl
  have h25 : sum 62 25=78987046277810 := sum_step h0 (by decide +kernel : part 62 0 25=78987046277810)
  have h50 : sum 62 50=148597258072205 := sum_step h25 (by decide +kernel : part 62 25 25=69610211794395)
  have h75 : sum 62 75=206423573973403 := sum_step h50 (by decide +kernel : part 62 50 25=57826315901198)
  have h100 : sum 62 100=251575297426518 := sum_step h75 (by decide +kernel : part 62 75 25=45151723453115)
  have h125 : sum 62 125=284595152642455 := sum_step h100 (by decide +kernel : part 62 100 25=33019855215937)
  have h150 : sum 62 150=306955544623828 := sum_step h125 (by decide +kernel : part 62 125 25=22360391981373)
  have h175 : sum 62 175=320806430482731 := sum_step h150 (by decide +kernel : part 62 150 25=13850885858903)
  have h200 : sum 62 200=328471313264184 := sum_step h175 (by decide +kernel : part 62 175 25=7664882781453)
  have h225 : sum 62 225=332084719603283 := sum_step h200 (by decide +kernel : part 62 200 25=3613406339099)
  have h250 : sum 62 250=333434987181592 := sum_step h225 (by decide +kernel : part 62 225 25=1350267578309)
  have h275 : sum 62 275=333756889071463 := sum_step h250 (by decide +kernel : part 62 250 25=321901889871)
  have h300 : sum 62 300=333783733569454 := sum_step h275 (by decide +kernel : part 62 275 25=26844497991)
  have h325 : sum 62 325=333853797345255 := sum_step h300 (by decide +kernel : part 62 300 25=70063775801)
  have h350 : sum 62 350=333980723409251 := sum_step h325 (by decide +kernel : part 62 325 25=126926063996)
  have h375 : sum 62 375=334074585926666 := sum_step h350 (by decide +kernel : part 62 350 25=93862517415)
  have h400 : sum 62 400=334095416458044 := sum_step h375 (by decide +kernel : part 62 375 25=20830531378)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row63 : strongRow 63=true := by
  have h0 : sum 63 0=0 := rfl
  have h25 : sum 63 25=79429790652282 := sum_step h0 (by decide +kernel : part 63 0 25=79429790652282)
  have h50 : sum 63 50=149409025428864 := sum_step h25 (by decide +kernel : part 63 25 25=69979234776582)
  have h75 : sum 63 75=207495118796895 := sum_step h50 (by decide +kernel : part 63 50 25=58086093368031)
  have h100 : sum 63 100=252813133694945 := sum_step h75 (by decide +kernel : part 63 75 25=45318014898050)
  have h125 : sum 63 125=285876860248180 := sum_step h100 (by decide +kernel : part 63 100 25=33063726553235)
  have h150 : sum 63 150=308230026479022 := sum_step h125 (by decide +kernel : part 63 125 25=22353166230842)
  have h175 : sum 63 175=322024861428117 := sum_step h150 (by decide +kernel : part 63 150 25=13794834949095)
  have h200 : sum 63 200=329611957922220 := sum_step h175 (by decide +kernel : part 63 175 25=7587096494103)
  have h225 : sum 63 225=333173711121726 := sum_step h200 (by decide +kernel : part 63 200 25=3561753199506)
  have h250 : sum 63 250=334482174463193 := sum_step h225 (by decide +kernel : part 63 225 25=1308463341467)
  have h275 : sum 63 275=334785177542993 := sum_step h250 (by decide +kernel : part 63 250 25=303003079800)
  have h300 : sum 63 300=334809997621139 := sum_step h275 (by decide +kernel : part 63 275 25=24820078146)
  have h325 : sum 63 325=334887524383057 := sum_step h300 (by decide +kernel : part 63 300 25=77526761918)
  have h350 : sum 63 350=335021335474983 := sum_step h325 (by decide +kernel : part 63 325 25=133811091926)
  have h375 : sum 63 375=335118746853645 := sum_step h350 (by decide +kernel : part 63 350 25=97411378662)
  have h400 : sum 63 400=335140170735872 := sum_step h375 (by decide +kernel : part 63 375 25=21423882227)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row64 : strongRow 64=true := by
  have h0 : sum 64 0=0 := rfl
  have h25 : sum 64 25=79864458610613 := sum_step h0 (by decide +kernel : part 64 0 25=79864458610613)
  have h50 : sum 64 50=150210167841592 := sum_step h25 (by decide +kernel : part 64 25 25=70345709230979)
  have h75 : sum 64 75=208564517212535 := sum_step h50 (by decide +kernel : part 64 50 25=58354349370943)
  have h100 : sum 64 100=254048194622561 := sum_step h75 (by decide +kernel : part 64 75 25=45483677410026)
  have h125 : sum 64 125=287158863434619 := sum_step h100 (by decide +kernel : part 64 100 25=33110668812058)
  have h150 : sum 64 150=309490030175548 := sum_step h125 (by decide +kernel : part 64 125 25=22331166740929)
  have h175 : sum 64 175=323227868388016 := sum_step h150 (by decide +kernel : part 64 150 25=13737838212468)
  have h200 : sum 64 200=330746330976922 := sum_step h175 (by decide +kernel : part 64 175 25=7518462588906)
  have h225 : sum 64 225=334242172011879 := sum_step h200 (by decide +kernel : part 64 200 25=3495841034957)
  have h250 : sum 64 250=335509301070077 := sum_step h225 (by decide +kernel : part 64 225 25=1267129058198)
  have h275 : sum 64 275=335793538028385 := sum_step h250 (by decide +kernel : part 64 250 25=284236958308)
  have h300 : sum 64 300=335816854343979 := sum_step h275 (by decide +kernel : part 64 275 25=23316315594)
  have h325 : sum 64 325=335902232755017 := sum_step h300 (by decide +kernel : part 64 300 25=85378411038)
  have h350 : sum 64 350=336043361610618 := sum_step h325 (by decide +kernel : part 64 325 25=141128855601)
  have h375 : sum 64 375=336144243907317 := sum_step h350 (by decide +kernel : part 64 350 25=100882296699)
  have h400 : sum 64 400=336166201297417 := sum_step h375 (by decide +kernel : part 64 375 25=21957390100)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row65 : strongRow 65=true := by
  have h0 : sum 65 0=0 := rfl
  have h25 : sum 65 25=80303529613981 := sum_step h0 (by decide +kernel : part 65 0 25=80303529613981)
  have h50 : sum 65 50=151024412575703 := sum_step h25 (by decide +kernel : part 65 25 25=70720882961722)
  have h75 : sum 65 75=209639844839991 := sum_step h50 (by decide +kernel : part 65 50 25=58615432264288)
  have h100 : sum 65 100=255269969146823 := sum_step h75 (by decide +kernel : part 65 75 25=45630124306832)
  have h125 : sum 65 125=288444560033632 := sum_step h100 (by decide +kernel : part 65 100 25=33174590886809)
  have h150 : sum 65 150=310756630870376 := sum_step h125 (by decide +kernel : part 65 125 25=22312070836744)
  have h175 : sum 65 175=324436542071363 := sum_step h150 (by decide +kernel : part 65 150 25=13679911200987)
  have h200 : sum 65 200=331876868025225 := sum_step h175 (by decide +kernel : part 65 175 25=7440325953862)
  have h225 : sum 65 225=335317009986843 := sum_step h200 (by decide +kernel : part 65 200 25=3440141961618)
  have h250 : sum 65 250=336543294078535 := sum_step h225 (by decide +kernel : part 65 225 25=1226284091692)
  have h275 : sum 65 275=336809399333062 := sum_step h250 (by decide +kernel : part 65 250 25=266105254527)
  have h300 : sum 65 300=336832241936925 := sum_step h275 (by decide +kernel : part 65 275 25=22842603863)
  have h325 : sum 65 325=336925531147390 := sum_step h300 (by decide +kernel : part 65 300 25=93289210465)
  have h350 : sum 65 350=337073966150743 := sum_step h325 (by decide +kernel : part 65 325 25=148435003353)
  have h375 : sum 65 375=337178467240704 := sum_step h350 (by decide +kernel : part 65 350 25=104501089961)
  have h400 : sum 65 400=337200984570401 := sum_step h375 (by decide +kernel : part 65 375 25=22517329697)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows60 : rows 60 6=true := by
  change ((((((true && strongRow 60) && strongRow 61) && strongRow 62) && strongRow 63) && strongRow 64) && strongRow 65) = true
  simp only [row60,row61,row62,row63,row64,row65,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
