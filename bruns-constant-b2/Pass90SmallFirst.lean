import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row0 : strongRow 0=true := by
  have h0 : sum 0 0=0 := rfl
  have h25 : sum 0 25=54149476032382 := sum_step h0 (by decide +kernel : part 0 0 25=54149476032382)
  have h50 : sum 0 50=102318508392933 := sum_step h25 (by decide +kernel : part 0 25 25=48169032360551)
  have h75 : sum 0 75=143691575294117 := sum_step h50 (by decide +kernel : part 0 50 25=41373066901184)
  have h100 : sum 0 100=177969660900596 := sum_step h75 (by decide +kernel : part 0 75 25=34278085606479)
  have h125 : sum 0 125=205303656907324 := sum_step h100 (by decide +kernel : part 0 100 25=27333996006728)
  have h150 : sum 0 150=226214194588167 := sum_step h125 (by decide +kernel : part 0 125 25=20910537680843)
  have h175 : sum 0 175=241482923406621 := sum_step h150 (by decide +kernel : part 0 150 25=15268728818454)
  have h200 : sum 0 200=252049099626230 := sum_step h175 (by decide +kernel : part 0 175 25=10566176219609)
  have h225 : sum 0 225=258907330934939 := sum_step h200 (by decide +kernel : part 0 200 25=6858231308709)
  have h250 : sum 0 250=263022684389270 := sum_step h225 (by decide +kernel : part 0 225 25=4115353454331)
  have h275 : sum 0 275=265254696226941 := sum_step h250 (by decide +kernel : part 0 250 25=2232011837671)
  have h300 : sum 0 300=266310438380225 := sum_step h275 (by decide +kernel : part 0 275 25=1055742153284)
  have h325 : sum 0 325=266719768590524 := sum_step h300 (by decide +kernel : part 0 300 25=409330210299)
  have h350 : sum 0 350=266835337497947 := sum_step h325 (by decide +kernel : part 0 325 25=115568907423)
  have h375 : sum 0 375=266853366736899 := sum_step h350 (by decide +kernel : part 0 350 25=18029238952)
  have h400 : sum 0 400=266854033627329 := sum_step h375 (by decide +kernel : part 0 375 25=666890430)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row1 : strongRow 1=true := by
  have h0 : sum 1 0=0 := rfl
  have h25 : sum 1 25=54515549310024 := sum_step h0 (by decide +kernel : part 1 0 25=54515549310024)
  have h50 : sum 1 50=103010671221841 := sum_step h25 (by decide +kernel : part 1 25 25=48495121911817)
  have h75 : sum 1 75=144647589111322 := sum_step h50 (by decide +kernel : part 1 50 25=41636917889481)
  have h100 : sum 1 100=179121979331091 := sum_step h75 (by decide +kernel : part 1 75 25=34474390219769)
  have h125 : sum 1 125=206583215884553 := sum_step h100 (by decide +kernel : part 1 100 25=27461236553462)
  have h150 : sum 1 150=227560047487748 := sum_step h125 (by decide +kernel : part 1 125 25=20976831603195)
  have h175 : sum 1 175=242847161819493 := sum_step h150 (by decide +kernel : part 1 150 25=15287114331745)
  have h200 : sum 1 200=253400924224676 := sum_step h175 (by decide +kernel : part 1 175 25=10553762405183)
  have h225 : sum 1 225=260228682966912 := sum_step h200 (by decide +kernel : part 1 200 25=6827758742236)
  have h250 : sum 1 250=264307274595590 := sum_step h225 (by decide +kernel : part 1 225 25=4078591628678)
  have h275 : sum 1 275=266507800456270 := sum_step h250 (by decide +kernel : part 1 250 25=2200525860680)
  have h300 : sum 1 300=267539991107809 := sum_step h275 (by decide +kernel : part 1 275 25=1032190651539)
  have h325 : sum 1 325=267935398238333 := sum_step h300 (by decide +kernel : part 1 300 25=395407130524)
  have h350 : sum 1 350=268044857281022 := sum_step h325 (by decide +kernel : part 1 325 25=109459042689)
  have h375 : sum 1 375=268061257990080 := sum_step h350 (by decide +kernel : part 1 350 25=16400709058)
  have h400 : sum 1 400=268061799802225 := sum_step h375 (by decide +kernel : part 1 375 25=541812145)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row2 : strongRow 2=true := by
  have h0 : sum 2 0=0 := rfl
  have h25 : sum 2 25=54881058784116 := sum_step h0 (by decide +kernel : part 2 0 25=54881058784116)
  have h50 : sum 2 50=103697599107789 := sum_step h25 (by decide +kernel : part 2 25 25=48816540323673)
  have h75 : sum 2 75=145594830418403 := sum_step h50 (by decide +kernel : part 2 50 25=41897231310614)
  have h100 : sum 2 100=180256059340106 := sum_step h75 (by decide +kernel : part 2 75 25=34661228921703)
  have h125 : sum 2 125=207836614686907 := sum_step h100 (by decide +kernel : part 2 100 25=27580555346801)
  have h150 : sum 2 150=228874008358725 := sum_step h125 (by decide +kernel : part 2 125 25=21037393671818)
  have h175 : sum 2 175=244172100298953 := sum_step h150 (by decide +kernel : part 2 150 25=15298091940228)
  have h200 : sum 2 200=254705402890966 := sum_step h175 (by decide +kernel : part 2 175 25=10533302592013)
  have h225 : sum 2 225=261496543798517 := sum_step h200 (by decide +kernel : part 2 200 25=6791140907551)
  have h250 : sum 2 250=265537006873720 := sum_step h225 (by decide +kernel : part 2 225 25=4040463075203)
  have h275 : sum 2 275=267702706142027 := sum_step h250 (by decide +kernel : part 2 250 25=2165699268307)
  have h300 : sum 2 300=268710335386388 := sum_step h275 (by decide +kernel : part 2 275 25=1007629244361)
  have h325 : sum 2 325=269091613076300 := sum_step h300 (by decide +kernel : part 2 300 25=381277689912)
  have h350 : sum 2 350=269194880231234 := sum_step h325 (by decide +kernel : part 2 325 25=103267154934)
  have h375 : sum 2 375=269209653449235 := sum_step h350 (by decide +kernel : part 2 350 25=14773218001)
  have h400 : sum 2 400=269210080543178 := sum_step h375 (by decide +kernel : part 2 375 25=427093943)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row3 : strongRow 3=true := by
  have h0 : sum 3 0=0 := rfl
  have h25 : sum 3 25=55248043231654 := sum_step h0 (by decide +kernel : part 3 0 25=55248043231654)
  have h50 : sum 3 50=104387288289357 := sum_step h25 (by decide +kernel : part 3 25 25=49139245057703)
  have h75 : sum 3 75=146547154286581 := sum_step h50 (by decide +kernel : part 3 50 25=42159865997224)
  have h100 : sum 3 100=181394895454726 := sum_step h75 (by decide +kernel : part 3 75 25=34847741168145)
  have h125 : sum 3 125=209093968253798 := sum_step h100 (by decide +kernel : part 3 100 25=27699072799072)
  have h150 : sum 3 150=230190975448654 := sum_step h125 (by decide +kernel : part 3 125 25=21097007194856)
  have h175 : sum 3 175=245499035642784 := sum_step h150 (by decide +kernel : part 3 150 25=15308060194130)
  have h200 : sum 3 200=256010904870601 := sum_step h175 (by decide +kernel : part 3 175 25=10511869227817)
  have h225 : sum 3 225=262767429606205 := sum_step h200 (by decide +kernel : part 3 200 25=6756524735604)
  have h250 : sum 3 250=266768397159122 := sum_step h225 (by decide +kernel : part 3 225 25=4000967552917)
  have h275 : sum 3 275=268899726574257 := sum_step h250 (by decide +kernel : part 3 250 25=2131329415135)
  have h300 : sum 3 300=269883090747789 := sum_step h275 (by decide +kernel : part 3 275 25=983364173532)
  have h325 : sum 3 325=270250358595961 := sum_step h300 (by decide +kernel : part 3 300 25=367267848172)
  have h350 : sum 3 350=270347491806482 := sum_step h325 (by decide +kernel : part 3 325 25=97133210521)
  have h375 : sum 3 375=270360766427311 := sum_step h350 (by decide +kernel : part 3 350 25=13274620829)
  have h400 : sum 3 400=270361097403935 := sum_step h375 (by decide +kernel : part 3 375 25=330976624)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row4 : strongRow 4=true := by
  have h0 : sum 4 0=0 := rfl
  have h25 : sum 4 25=55615784297663 := sum_step h0 (by decide +kernel : part 4 0 25=55615784297663)
  have h50 : sum 4 50=105078196022117 := sum_step h25 (by decide +kernel : part 4 25 25=49462411724454)
  have h75 : sum 4 75=147492961003789 := sum_step h50 (by decide +kernel : part 4 50 25=42414764981672)
  have h100 : sum 4 100=182529326165444 := sum_step h75 (by decide +kernel : part 4 75 25=35036365161655)
  have h125 : sum 4 125=210343633635389 := sum_step h100 (by decide +kernel : part 4 100 25=27814307469945)
  have h150 : sum 4 150=231491996713614 := sum_step h125 (by decide +kernel : part 4 125 25=21148363078225)
  have h175 : sum 4 175=246808571542791 := sum_step h150 (by decide +kernel : part 4 150 25=15316574829177)
  have h200 : sum 4 200=257297831225783 := sum_step h175 (by decide +kernel : part 4 175 25=10489259682992)
  have h225 : sum 4 225=264014701614591 := sum_step h200 (by decide +kernel : part 4 200 25=6716870388808)
  have h250 : sum 4 250=267974367937669 := sum_step h225 (by decide +kernel : part 4 225 25=3959666323078)
  have h275 : sum 4 275=270070587846634 := sum_step h250 (by decide +kernel : part 4 250 25=2096219908965)
  have h300 : sum 4 300=271029193993966 := sum_step h275 (by decide +kernel : part 4 275 25=958606147332)
  have h325 : sum 4 325=271382239906544 := sum_step h300 (by decide +kernel : part 4 300 25=353045912578)
  have h350 : sum 4 350=271473504806396 := sum_step h325 (by decide +kernel : part 4 325 25=91264899852)
  have h375 : sum 4 375=271485307548659 := sum_step h350 (by decide +kernel : part 4 350 25=11802742263)
  have h400 : sum 4 400=271485556880652 := sum_step h375 (by decide +kernel : part 4 375 25=249331993)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row5 : strongRow 5=true := by
  have h0 : sum 5 0=0 := rfl
  have h25 : sum 5 25=55985480990349 := sum_step h0 (by decide +kernel : part 5 0 25=55985480990349)
  have h50 : sum 5 50=105771728300491 := sum_step h25 (by decide +kernel : part 5 25 25=49786247310142)
  have h75 : sum 5 75=148449584146328 := sum_step h50 (by decide +kernel : part 5 50 25=42677855845837)
  have h100 : sum 5 100=183674269933154 := sum_step h75 (by decide +kernel : part 5 75 25=35224685786826)
  have h125 : sum 5 125=211607993144841 := sum_step h100 (by decide +kernel : part 5 100 25=27933723211687)
  have h150 : sum 5 150=232811272823606 := sum_step h125 (by decide +kernel : part 5 125 25=21203279678765)
  have h175 : sum 5 175=248137470040380 := sum_step h150 (by decide +kernel : part 5 150 25=15326197216774)
  have h200 : sum 5 200=258604857489344 := sum_step h175 (by decide +kernel : part 5 175 25=10467387448964)
  have h225 : sum 5 225=265284174394878 := sum_step h200 (by decide +kernel : part 5 200 25=6679316905534)
  have h250 : sum 5 250=269204279812313 := sum_step h225 (by decide +kernel : part 5 225 25=3920105417435)
  have h275 : sum 5 275=271265894877271 := sum_step h250 (by decide +kernel : part 5 250 25=2061615064958)
  have h300 : sum 5 300=272200537624825 := sum_step h275 (by decide +kernel : part 5 275 25=934642747554)
  have h325 : sum 5 325=272539944332036 := sum_step h300 (by decide +kernel : part 5 300 25=339406707211)
  have h350 : sum 5 350=272625522433259 := sum_step h325 (by decide +kernel : part 5 325 25=85578101223)
  have h375 : sum 5 375=272635983539976 := sum_step h350 (by decide +kernel : part 5 350 25=10461106717)
  have h400 : sum 5 400=272636170315029 := sum_step h375 (by decide +kernel : part 5 375 25=186775053)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows0 : rows 0 6=true := by
  change ((((((true && strongRow 0) && strongRow 1) && strongRow 2) && strongRow 3) && strongRow 4) && strongRow 5) = true
  simp only [row0,row1,row2,row3,row4,row5,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
