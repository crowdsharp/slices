import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row66 : strongRow 66=true := by
  have h0 : sum 66 0=0 := rfl
  have h25 : sum 66 25=80747329967791 := sum_step h0 (by decide +kernel : part 66 0 25=80747329967791)
  have h50 : sum 66 50=151835455951640 := sum_step h25 (by decide +kernel : part 66 25 25=71088125983849)
  have h75 : sum 66 75=210722933349861 := sum_step h50 (by decide +kernel : part 66 50 25=58887477398221)
  have h100 : sum 66 100=256507955547979 := sum_step h75 (by decide +kernel : part 66 75 25=45785022198118)
  have h125 : sum 66 125=289736567256169 := sum_step h100 (by decide +kernel : part 66 100 25=33228611708190)
  have h150 : sum 66 150=312036267074961 := sum_step h125 (by decide +kernel : part 66 125 25=22299699818792)
  have h175 : sum 66 175=325654625514446 := sum_step h150 (by decide +kernel : part 66 150 25=13618358439485)
  have h200 : sum 66 200=333028577219311 := sum_step h175 (by decide +kernel : part 66 175 25=7373951704865)
  have h225 : sum 66 225=336405120514310 := sum_step h200 (by decide +kernel : part 66 200 25=3376543294999)
  have h250 : sum 66 250=337593018416299 := sum_step h225 (by decide +kernel : part 66 225 25=1187897901989)
  have h275 : sum 66 275=337841663910984 := sum_step h250 (by decide +kernel : part 66 250 25=248645494685)
  have h300 : sum 66 300=337864663251015 := sum_step h275 (by decide +kernel : part 66 275 25=22999340031)
  have h325 : sum 66 325=337966267950346 := sum_step h300 (by decide +kernel : part 66 300 25=101604699331)
  have h350 : sum 66 350=338122179977428 := sum_step h325 (by decide +kernel : part 66 325 25=155912027082)
  have h375 : sum 66 375=338230200954986 := sum_step h350 (by decide +kernel : part 66 350 25=108020977558)
  have h400 : sum 66 400=338253291479049 := sum_step h375 (by decide +kernel : part 66 375 25=23090524063)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row67 : strongRow 67=true := by
  have h0 : sum 67 0=0 := rfl
  have h25 : sum 67 25=81188612879284 := sum_step h0 (by decide +kernel : part 67 0 25=81188612879284)
  have h50 : sum 67 50=152650077300042 := sum_step h25 (by decide +kernel : part 67 25 25=71461464420758)
  have h75 : sum 67 75=211806199748923 := sum_step h50 (by decide +kernel : part 67 50 25=59156122448881)
  have h100 : sum 67 100=257745377081541 := sum_step h75 (by decide +kernel : part 67 75 25=45939177332618)
  have h125 : sum 67 125=291030714229037 := sum_step h100 (by decide +kernel : part 67 100 25=33285337147496)
  have h150 : sum 67 150=313308348159301 := sum_step h125 (by decide +kernel : part 67 125 25=22277633930264)
  have h175 : sum 67 175=326861400604371 := sum_step h150 (by decide +kernel : part 67 150 25=13553052445070)
  have h200 : sum 67 200=334163435154702 := sum_step h175 (by decide +kernel : part 67 175 25=7302034550331)
  have h225 : sum 67 225=337482073041397 := sum_step h200 (by decide +kernel : part 67 200 25=3318637886695)
  have h250 : sum 67 250=338631947655141 := sum_step h225 (by decide +kernel : part 67 225 25=1149874613744)
  have h275 : sum 67 275=338863623524423 := sum_step h250 (by decide +kernel : part 67 250 25=231675869282)
  have h300 : sum 67 300=338887353652497 := sum_step h275 (by decide +kernel : part 67 275 25=23730128074)
  have h325 : sum 67 325=338997713840562 := sum_step h300 (by decide +kernel : part 67 300 25=110360188065)
  have h350 : sum 67 350=339161331523170 := sum_step h325 (by decide +kernel : part 67 325 25=163617682608)
  have h375 : sum 67 375=339272905687117 := sum_step h350 (by decide +kernel : part 67 350 25=111574163947)
  have h400 : sum 67 400=339296536196749 := sum_step h375 (by decide +kernel : part 67 375 25=23630509632)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row68 : strongRow 68=true := by
  have h0 : sum 68 0=0 := rfl
  have h25 : sum 68 25=81629937527295 := sum_step h0 (by decide +kernel : part 68 0 25=81629937527295)
  have h50 : sum 68 50=153465913222825 := sum_step h25 (by decide +kernel : part 68 25 25=71835975695530)
  have h75 : sum 68 75=212878464327095 := sum_step h50 (by decide +kernel : part 68 50 25=59412551104270)
  have h100 : sum 68 100=258971002189606 := sum_step h75 (by decide +kernel : part 68 75 25=46092537862511)
  have h125 : sum 68 125=292293940788573 := sum_step h100 (by decide +kernel : part 68 100 25=33322938598967)
  have h150 : sum 68 150=314549010787807 := sum_step h125 (by decide +kernel : part 68 125 25=22255069999234)
  have h175 : sum 68 175=328035685241735 := sum_step h150 (by decide +kernel : part 68 150 25=13486674453928)
  have h200 : sum 68 200=335266449108578 := sum_step h175 (by decide +kernel : part 68 175 25=7230763866843)
  have h225 : sum 68 225=338520669528137 := sum_step h200 (by decide +kernel : part 68 200 25=3254220419559)
  have h250 : sum 68 250=339632060805007 := sum_step h225 (by decide +kernel : part 68 225 25=1111391276870)
  have h275 : sum 68 275=339846764562876 := sum_step h250 (by decide +kernel : part 68 250 25=214703757869)
  have h300 : sum 68 300=339872145069502 := sum_step h275 (by decide +kernel : part 68 275 25=25380506626)
  have h325 : sum 68 325=339991717297101 := sum_step h300 (by decide +kernel : part 68 300 25=119572227599)
  have h350 : sum 68 350=340163138747467 := sum_step h325 (by decide +kernel : part 68 325 25=171421450366)
  have h375 : sum 68 375=340278439771452 := sum_step h350 (by decide +kernel : part 68 350 25=115301023985)
  have h400 : sum 68 400=340302628639283 := sum_step h375 (by decide +kernel : part 68 375 25=24188867831)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row69 : strongRow 69=true := by
  have h0 : sum 69 0=0 := rfl
  have h25 : sum 69 25=82075782534914 := sum_step h0 (by decide +kernel : part 69 0 25=82075782534914)
  have h50 : sum 69 50=154283092449986 := sum_step h25 (by decide +kernel : part 69 25 25=72207309915072)
  have h75 : sum 69 75=213976244997510 := sum_step h50 (by decide +kernel : part 69 50 25=59693152547524)
  have h100 : sum 69 100=260216551438952 := sum_step h75 (by decide +kernel : part 69 75 25=46240306441442)
  have h125 : sum 69 125=293603244575980 := sum_step h100 (by decide +kernel : part 69 100 25=33386693137028)
  have h150 : sum 69 150=315834169246181 := sum_step h125 (by decide +kernel : part 69 125 25=22230924670201)
  have h175 : sum 69 175=329263501276046 := sum_step h150 (by decide +kernel : part 69 150 25=13429332029865)
  have h200 : sum 69 200=336421167841676 := sum_step h175 (by decide +kernel : part 69 175 25=7157666565630)
  have h225 : sum 69 225=339619918003845 := sum_step h200 (by decide +kernel : part 69 200 25=3198750162169)
  have h250 : sum 69 250=340693696348403 := sum_step h225 (by decide +kernel : part 69 225 25=1073778344558)
  have h275 : sum 69 275=340893161165456 := sum_step h250 (by decide +kernel : part 69 250 25=199464817053)
  have h300 : sum 69 300=340920882254743 := sum_step h275 (by decide +kernel : part 69 275 25=27721089287)
  have h325 : sum 69 325=341049609282244 := sum_step h300 (by decide +kernel : part 69 300 25=128727027501)
  have h350 : sum 69 350=341228988131475 := sum_step h325 (by decide +kernel : part 69 325 25=179378849231)
  have h375 : sum 69 375=341347798498070 := sum_step h350 (by decide +kernel : part 69 350 25=118810366595)
  have h400 : sum 69 400=341372537791316 := sum_step h375 (by decide +kernel : part 69 375 25=24739293246)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row70 : strongRow 70=true := by
  have h0 : sum 70 0=0 := rfl
  have h25 : sum 70 25=82521103328264 := sum_step h0 (by decide +kernel : part 70 0 25=82521103328264)
  have h50 : sum 70 50=155098176008455 := sum_step h25 (by decide +kernel : part 70 25 25=72577072680191)
  have h75 : sum 70 75=215046885468960 := sum_step h50 (by decide +kernel : part 70 50 25=59948709460505)
  have h100 : sum 70 100=261434091025773 := sum_step h75 (by decide +kernel : part 70 75 25=46387205556813)
  have h125 : sum 70 125=294860665051684 := sum_step h100 (by decide +kernel : part 70 100 25=33426574025911)
  have h150 : sum 70 150=317062794779620 := sum_step h125 (by decide +kernel : part 70 125 25=22202129727936)
  have h175 : sum 70 175=330426695403677 := sum_step h150 (by decide +kernel : part 70 150 25=13363900624057)
  have h200 : sum 70 200=337509841682910 := sum_step h175 (by decide +kernel : part 70 175 25=7083146279233)
  have h225 : sum 70 225=340644440108633 := sum_step h200 (by decide +kernel : part 70 200 25=3134598425723)
  have h250 : sum 70 250=341679491904253 := sum_step h225 (by decide +kernel : part 70 225 25=1035051795620)
  have h275 : sum 70 275=341863863551229 := sum_step h250 (by decide +kernel : part 70 250 25=184371646976)
  have h300 : sum 70 300=341894841700466 := sum_step h275 (by decide +kernel : part 70 275 25=30978149237)
  have h325 : sum 70 325=342033475265668 := sum_step h300 (by decide +kernel : part 70 300 25=138633565202)
  have h350 : sum 70 350=342220965546029 := sum_step h325 (by decide +kernel : part 70 325 25=187490280361)
  have h375 : sum 70 375=342343470349549 := sum_step h350 (by decide +kernel : part 70 350 25=122504803520)
  have h400 : sum 70 400=342368763024756 := sum_step h375 (by decide +kernel : part 70 375 25=25292675207)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row71 : strongRow 71=true := by
  have h0 : sum 71 0=0 := rfl
  have h25 : sum 71 25=82968067534388 := sum_step h0 (by decide +kernel : part 71 0 25=82968067534388)
  have h50 : sum 71 50=155926881677604 := sum_step h25 (by decide +kernel : part 71 25 25=72958814143216)
  have h75 : sum 71 75=216148263148581 := sum_step h50 (by decide +kernel : part 71 50 25=60221381470977)
  have h100 : sum 71 100=262691239234679 := sum_step h75 (by decide +kernel : part 71 75 25=46542976086098)
  have h125 : sum 71 125=296174684727140 := sum_step h100 (by decide +kernel : part 71 100 25=33483445492461)
  have h150 : sum 71 150=318354229379337 := sum_step h125 (by decide +kernel : part 71 125 25=22179544652197)
  have h175 : sum 71 175=331658306128184 := sum_step h150 (by decide +kernel : part 71 150 25=13304076748847)
  have h200 : sum 71 200=338669518019270 := sum_step h175 (by decide +kernel : part 71 175 25=7011211891086)
  have h225 : sum 71 225=341747571196789 := sum_step h200 (by decide +kernel : part 71 200 25=3078053177519)
  have h250 : sum 71 250=342746606034718 := sum_step h225 (by decide +kernel : part 71 225 25=999034837929)
  have h275 : sum 71 275=342916927156484 := sum_step h250 (by decide +kernel : part 71 250 25=170321121766)
  have h300 : sum 71 300=342951621922646 := sum_step h275 (by decide +kernel : part 71 275 25=34694766162)
  have h325 : sum 71 325=343100273860306 := sum_step h300 (by decide +kernel : part 71 300 25=148651937660)
  have h350 : sum 71 350=343295756864731 := sum_step h325 (by decide +kernel : part 71 325 25=195483004425)
  have h375 : sum 71 375=343421895240953 := sum_step h350 (by decide +kernel : part 71 350 25=126138376222)
  have h400 : sum 71 400=343447710470958 := sum_step h375 (by decide +kernel : part 71 375 25=25815230005)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows66 : rows 66 6=true := by
  change ((((((true && strongRow 66) && strongRow 67) && strongRow 68) && strongRow 69) && strongRow 70) && strongRow 71) = true
  simp only [row66,row67,row68,row69,row70,row71,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
