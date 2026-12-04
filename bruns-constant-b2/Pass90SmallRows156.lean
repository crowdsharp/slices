import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row156 : strongRow 156=true := by
  have h0 : sum 156 0=0 := rfl
  have h25 : sum 156 25=125121905457208 := sum_step h0 (by decide +kernel : part 156 0 25=125121905457208)
  have h50 : sum 156 50=231939277420323 := sum_step h25 (by decide +kernel : part 156 25 25=106817371963115)
  have h75 : sum 156 75=313768179290296 := sum_step h50 (by decide +kernel : part 156 50 25=81828901869973)
  have h100 : sum 156 100=369453597889259 := sum_step h75 (by decide +kernel : part 156 75 25=55685418598963)
  have h125 : sum 156 125=402364974476882 := sum_step h100 (by decide +kernel : part 156 100 25=32911376587623)
  have h150 : sum 156 150=418503634398974 := sum_step h125 (by decide +kernel : part 156 125 25=16138659922092)
  have h175 : sum 156 175=424436213356052 := sum_step h150 (by decide +kernel : part 156 150 25=5932578957078)
  have h200 : sum 156 200=425655668667082 := sum_step h175 (by decide +kernel : part 156 175 25=1219455311030)
  have h225 : sum 156 225=425810760462151 := sum_step h200 (by decide +kernel : part 156 200 25=155091795069)
  have h250 : sum 156 250=426724695939904 := sum_step h225 (by decide +kernel : part 156 225 25=913935477753)
  have h275 : sum 156 275=428417601316384 := sum_step h250 (by decide +kernel : part 156 250 25=1692905376480)
  have h300 : sum 156 300=430258528747390 := sum_step h275 (by decide +kernel : part 156 275 25=1840927431006)
  have h325 : sum 156 325=431661015965571 := sum_step h300 (by decide +kernel : part 156 300 25=1402487218181)
  have h350 : sum 156 350=432412748228143 := sum_step h325 (by decide +kernel : part 156 325 25=751732262572)
  have h375 : sum 156 375=432659084185988 := sum_step h350 (by decide +kernel : part 156 350 25=246335957845)
  have h400 : sum 156 400=432687015469475 := sum_step h375 (by decide +kernel : part 156 375 25=27931283487)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row157 : strongRow 157=true := by
  have h0 : sum 157 0=0 := rfl
  have h25 : sum 157 25=125669845049404 := sum_step h0 (by decide +kernel : part 157 0 25=125669845049404)
  have h50 : sum 157 50=232920450527464 := sum_step h25 (by decide +kernel : part 157 25 25=107250605478060)
  have h75 : sum 157 75=315003289373555 := sum_step h50 (by decide +kernel : part 157 50 25=82082838846091)
  have h100 : sum 157 100=370766840612855 := sum_step h75 (by decide +kernel : part 157 75 25=55763551239300)
  have h125 : sum 157 125=403633581265949 := sum_step h100 (by decide +kernel : part 157 100 25=32866740653094)
  have h150 : sum 157 150=419682051213632 := sum_step h125 (by decide +kernel : part 157 125 25=16048469947683)
  have h175 : sum 157 175=425531311893128 := sum_step h150 (by decide +kernel : part 157 150 25=5849260679496)
  have h200 : sum 157 200=426707402174561 := sum_step h175 (by decide +kernel : part 157 175 25=1176090281433)
  have h225 : sum 157 225=426870646957722 := sum_step h200 (by decide +kernel : part 157 200 25=163244783161)
  have h250 : sum 157 250=427821289470080 := sum_step h225 (by decide +kernel : part 157 225 25=950642512358)
  have h275 : sum 157 275=429552266955492 := sum_step h250 (by decide +kernel : part 157 250 25=1730977485412)
  have h300 : sum 157 300=431417334342545 := sum_step h275 (by decide +kernel : part 157 275 25=1865067387053)
  have h325 : sum 157 325=432828490039587 := sum_step h300 (by decide +kernel : part 157 300 25=1411155697042)
  have h350 : sum 157 350=433579751033845 := sum_step h325 (by decide +kernel : part 157 325 25=751260994258)
  have h375 : sum 157 375=433824023780037 := sum_step h350 (by decide +kernel : part 157 350 25=244272746192)
  have h400 : sum 157 400=433851475997125 := sum_step h375 (by decide +kernel : part 157 375 25=27452217088)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row158 : strongRow 158=true := by
  have h0 : sum 158 0=0 := rfl
  have h25 : sum 158 25=126214751778559 := sum_step h0 (by decide +kernel : part 158 0 25=126214751778559)
  have h50 : sum 158 50=233880250956572 := sum_step h25 (by decide +kernel : part 158 25 25=107665499178013)
  have h75 : sum 158 75=316200835416294 := sum_step h50 (by decide +kernel : part 158 50 25=82320584459722)
  have h100 : sum 158 100=372016164378990 := sum_step h75 (by decide +kernel : part 158 75 25=55815328962696)
  have h125 : sum 158 125=404829343863879 := sum_step h100 (by decide +kernel : part 158 100 25=32813179484889)
  have h150 : sum 158 150=420764725861137 := sum_step h125 (by decide +kernel : part 158 125 25=15935381997258)
  have h175 : sum 158 175=426523539016164 := sum_step h150 (by decide +kernel : part 158 150 25=5758813155027)
  have h200 : sum 158 200=427656313265431 := sum_step h175 (by decide +kernel : part 158 175 25=1132774249267)
  have h225 : sum 158 225=427828336466977 := sum_step h200 (by decide +kernel : part 158 200 25=172023201546)
  have h250 : sum 158 250=428817478908409 := sum_step h225 (by decide +kernel : part 158 225 25=989142441432)
  have h275 : sum 158 275=430587325284007 := sum_step h250 (by decide +kernel : part 158 250 25=1769846375598)
  have h300 : sum 158 300=432477596675185 := sum_step h275 (by decide +kernel : part 158 275 25=1890271391178)
  have h325 : sum 158 325=433897357084116 := sum_step h300 (by decide +kernel : part 158 300 25=1419760408931)
  have h350 : sum 158 350=434647906764900 := sum_step h325 (by decide +kernel : part 158 325 25=750549680784)
  have h375 : sum 158 375=434890001959137 := sum_step h350 (by decide +kernel : part 158 350 25=242095194237)
  have h400 : sum 158 400=434916947015238 := sum_step h375 (by decide +kernel : part 158 375 25=26945056101)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row159 : strongRow 159=true := by
  have h0 : sum 159 0=0 := rfl
  have h25 : sum 159 25=126763083422053 := sum_step h0 (by decide +kernel : part 159 0 25=126763083422053)
  have h50 : sum 159 50=234852202336338 := sum_step h25 (by decide +kernel : part 159 25 25=108089118914285)
  have h75 : sum 159 75=317401289700852 := sum_step h50 (by decide +kernel : part 159 50 25=82549087364514)
  have h100 : sum 159 100=373275457993037 := sum_step h75 (by decide +kernel : part 159 75 25=55874168292185)
  have h125 : sum 159 125=406027266944459 := sum_step h100 (by decide +kernel : part 159 100 25=32751808951422)
  have h150 : sum 159 150=421860723110389 := sum_step h125 (by decide +kernel : part 159 125 25=15833456165930)
  have h175 : sum 159 175=427527880913256 := sum_step h150 (by decide +kernel : part 159 150 25=5667157802867)
  have h200 : sum 159 200=428617030045269 := sum_step h175 (by decide +kernel : part 159 175 25=1089149132013)
  have h225 : sum 159 225=428800174975524 := sum_step h200 (by decide +kernel : part 159 200 25=183144930255)
  have h250 : sum 159 250=429828422320457 := sum_step h225 (by decide +kernel : part 159 225 25=1028247344933)
  have h275 : sum 159 275=431637684336705 := sum_step h250 (by decide +kernel : part 159 250 25=1809262016248)
  have h300 : sum 159 300=433552274163439 := sum_step h275 (by decide +kernel : part 159 275 25=1914589826734)
  have h325 : sum 159 325=434980400616325 := sum_step h300 (by decide +kernel : part 159 300 25=1428126452886)
  have h350 : sum 159 350=435730037185364 := sum_step h325 (by decide +kernel : part 159 325 25=749636569039)
  have h375 : sum 159 375=435969873788991 := sum_step h350 (by decide +kernel : part 159 350 25=239836603627)
  have h400 : sum 159 400=435996303608150 := sum_step h375 (by decide +kernel : part 159 375 25=26429819159)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row160 : strongRow 160=true := by
  have h0 : sum 160 0=0 := rfl
  have h25 : sum 160 25=127302253364821 := sum_step h0 (by decide +kernel : part 160 0 25=127302253364821)
  have h50 : sum 160 50=235788774337857 := sum_step h25 (by decide +kernel : part 160 25 25=108486520973036)
  have h75 : sum 160 75=318548732778481 := sum_step h50 (by decide +kernel : part 160 50 25=82759958440624)
  have h100 : sum 160 100=374463256356739 := sum_step h75 (by decide +kernel : part 160 75 25=55914523578258)
  have h125 : sum 160 125=407122871787268 := sum_step h100 (by decide +kernel : part 160 100 25=32659615430529)
  have h150 : sum 160 150=422833537280684 := sum_step h125 (by decide +kernel : part 160 125 25=15710665493416)
  have h175 : sum 160 175=428404618507976 := sum_step h150 (by decide +kernel : part 160 150 25=5571081227292)
  have h200 : sum 160 200=429447809384023 := sum_step h175 (by decide +kernel : part 160 175 25=1043190876047)
  have h225 : sum 160 225=429642829193432 := sum_step h200 (by decide +kernel : part 160 200 25=195019809409)
  have h250 : sum 160 250=430712614231019 := sum_step h225 (by decide +kernel : part 160 225 25=1069785037587)
  have h275 : sum 160 275=432562948110052 := sum_step h250 (by decide +kernel : part 160 250 25=1850333879033)
  have h300 : sum 160 300=434502514703731 := sum_step h275 (by decide +kernel : part 160 275 25=1939566593679)
  have h325 : sum 160 325=435938917703929 := sum_step h300 (by decide +kernel : part 160 300 25=1436403000198)
  have h350 : sum 160 350=436687324730795 := sum_step h325 (by decide +kernel : part 160 325 25=748407026866)
  have h375 : sum 160 375=436924782824397 := sum_step h350 (by decide +kernel : part 160 350 25=237458093602)
  have h400 : sum 160 400=436950694373649 := sum_step h375 (by decide +kernel : part 160 375 25=25911549252)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row161 : strongRow 161=true := by
  have h0 : sum 161 0=0 := rfl
  have h25 : sum 161 25=127858589365507 := sum_step h0 (by decide +kernel : part 161 0 25=127858589365507)
  have h50 : sum 161 50=236787766806941 := sum_step h25 (by decide +kernel : part 161 25 25=108929177441434)
  have h75 : sum 161 75=319800300181239 := sum_step h50 (by decide +kernel : part 161 50 25=83012533374298)
  have h100 : sum 161 100=375796477193456 := sum_step h75 (by decide +kernel : part 161 75 25=55996177012217)
  have h125 : sum 161 125=408413248341114 := sum_step h100 (by decide +kernel : part 161 100 25=32616771147658)
  have h150 : sum 161 150=424030336086580 := sum_step h125 (by decide +kernel : part 161 125 25=15617087745466)
  have h175 : sum 161 175=429519031724455 := sum_step h150 (by decide +kernel : part 161 150 25=5488695637875)
  have h200 : sum 161 200=430523820732746 := sum_step h175 (by decide +kernel : part 161 175 25=1004789008291)
  have h225 : sum 161 225=430731326014409 := sum_step h200 (by decide +kernel : part 161 200 25=207505281663)
  have h250 : sum 161 250=431840263059912 := sum_step h225 (by decide +kernel : part 161 225 25=1108937045503)
  have h275 : sum 161 275=433728164649102 := sum_step h250 (by decide +kernel : part 161 250 25=1887901589190)
  have h300 : sum 161 300=435690977802985 := sum_step h275 (by decide +kernel : part 161 275 25=1962813153883)
  have h325 : sum 161 325=437134783664278 := sum_step h300 (by decide +kernel : part 161 300 25=1443805861293)
  have h350 : sum 161 350=437881861614414 := sum_step h325 (by decide +kernel : part 161 325 25=747077950136)
  have h375 : sum 161 375=438116999489529 := sum_step h350 (by decide +kernel : part 161 350 25=235137875115)
  have h400 : sum 161 400=438142407503658 := sum_step h375 (by decide +kernel : part 161 375 25=25408014129)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows156 : rows 156 6=true := by
  change ((((((true && strongRow 156) && strongRow 157) && strongRow 158) && strongRow 159) && strongRow 160) && strongRow 161) = true
  simp only [row156,row157,row158,row159,row160,row161,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
