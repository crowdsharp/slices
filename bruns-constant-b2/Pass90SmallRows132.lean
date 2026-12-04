import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row132 : strongRow 132=true := by
  have h0 : sum 132 0=0 := rfl
  have h25 : sum 132 25=112394169362781 := sum_step h0 (by decide +kernel : part 132 0 25=112394169362781)
  have h50 : sum 132 50=209291197611472 := sum_step h25 (by decide +kernel : part 132 25 25=96897028248691)
  have h75 : sum 132 75=285326569393067 := sum_step h50 (by decide +kernel : part 132 50 25=76035371781595)
  have h100 : sum 132 100=339226480484562 := sum_step h75 (by decide +kernel : part 132 75 25=53899911091495)
  have h125 : sum 132 125=373226037867485 := sum_step h100 (by decide +kernel : part 132 100 25=33999557382923)
  have h150 : sum 132 150=391722759641361 := sum_step h125 (by decide +kernel : part 132 125 25=18496721773876)
  have h175 : sum 132 175=399902076955325 := sum_step h150 (by decide +kernel : part 132 150 25=8179317313964)
  have h200 : sum 132 200=402447700331600 := sum_step h175 (by decide +kernel : part 132 175 25=2545623376275)
  have h225 : sum 132 225=402793846684901 := sum_step h200 (by decide +kernel : part 132 200 25=346146353301)
  have h250 : sum 132 250=403023615699150 := sum_step h225 (by decide +kernel : part 132 225 25=229769014249)
  have h275 : sum 132 275=403851991211279 := sum_step h250 (by decide +kernel : part 132 250 25=828375512129)
  have h300 : sum 132 300=405046312355658 := sum_step h275 (by decide +kernel : part 132 275 25=1194321144379)
  have h325 : sum 132 325=406145583773103 := sum_step h300 (by decide +kernel : part 132 300 25=1099271417445)
  have h350 : sum 132 350=406841459260204 := sum_step h325 (by decide +kernel : part 132 325 25=695875487101)
  have h375 : sum 132 375=407113181591928 := sum_step h350 (by decide +kernel : part 132 350 25=271722331724)
  have h400 : sum 132 400=407150487873492 := sum_step h375 (by decide +kernel : part 132 375 25=37306281564)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row133 : strongRow 133=true := by
  have h0 : sum 133 0=0 := rfl
  have h25 : sum 133 25=112912929040555 := sum_step h0 (by decide +kernel : part 133 0 25=112912929040555)
  have h50 : sum 133 50=210232156361597 := sum_step h25 (by decide +kernel : part 133 25 25=97319227321042)
  have h75 : sum 133 75=286518719181552 := sum_step h50 (by decide +kernel : part 133 50 25=76286562819955)
  have h100 : sum 133 100=340515267115317 := sum_step h75 (by decide +kernel : part 133 75 25=53996547933765)
  have h125 : sum 133 125=374484532188882 := sum_step h100 (by decide +kernel : part 133 100 25=33969265073565)
  have h150 : sum 133 150=392900758479523 := sum_step h125 (by decide +kernel : part 133 125 25=18416226290641)
  have h175 : sum 133 175=400988000908468 := sum_step h150 (by decide +kernel : part 133 150 25=8087242428945)
  have h200 : sum 133 200=403473883583683 := sum_step h175 (by decide +kernel : part 133 175 25=2485882675215)
  have h225 : sum 133 225=403797885446610 := sum_step h200 (by decide +kernel : part 133 200 25=324001862927)
  have h250 : sum 133 250=404046438362280 := sum_step h225 (by decide +kernel : part 133 225 25=248552915670)
  have h275 : sum 133 275=404906636568888 := sum_step h250 (by decide +kernel : part 133 250 25=860198206608)
  have h300 : sum 133 300=406127534081288 := sum_step h275 (by decide +kernel : part 133 275 25=1220897512400)
  have h325 : sum 133 325=407242146572776 := sum_step h300 (by decide +kernel : part 133 300 25=1114612491488)
  have h350 : sum 133 350=407942729617882 := sum_step h325 (by decide +kernel : part 133 325 25=700583045106)
  have h375 : sum 133 375=408214462159500 := sum_step h350 (by decide +kernel : part 133 350 25=271732541618)
  have h400 : sum 133 400=408251511404848 := sum_step h375 (by decide +kernel : part 133 375 25=37049245348)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row134 : strongRow 134=true := by
  have h0 : sum 134 0=0 := rfl
  have h25 : sum 134 25=113429998608242 := sum_step h0 (by decide +kernel : part 134 0 25=113429998608242)
  have h50 : sum 134 50=211155561537026 := sum_step h25 (by decide +kernel : part 134 25 25=97725562928784)
  have h75 : sum 134 75=287692567387034 := sum_step h50 (by decide +kernel : part 134 50 25=76537005850008)
  have h100 : sum 134 100=341777352994708 := sum_step h75 (by decide +kernel : part 134 75 25=54084785607674)
  have h125 : sum 134 125=375713856613812 := sum_step h100 (by decide +kernel : part 134 100 25=33936503619104)
  have h150 : sum 134 150=394036866486556 := sum_step h125 (by decide +kernel : part 134 125 25=18323009872744)
  have h175 : sum 134 175=402025813637058 := sum_step h150 (by decide +kernel : part 134 150 25=7988947150502)
  have h200 : sum 134 200=404449452693067 := sum_step h175 (by decide +kernel : part 134 175 25=2423639056009)
  have h225 : sum 134 225=404753191017828 := sum_step h200 (by decide +kernel : part 134 200 25=303738324761)
  have h250 : sum 134 250=405021438425051 := sum_step h225 (by decide +kernel : part 134 225 25=268247407223)
  have h275 : sum 134 275=405913568850371 := sum_step h250 (by decide +kernel : part 134 250 25=892130425320)
  have h300 : sum 134 300=407162666110031 := sum_step h275 (by decide +kernel : part 134 275 25=1249097259660)
  have h325 : sum 134 325=408292637911747 := sum_step h300 (by decide +kernel : part 134 300 25=1129971801716)
  have h350 : sum 134 350=408997811456425 := sum_step h325 (by decide +kernel : part 134 325 25=705173544678)
  have h375 : sum 134 375=409269434875287 := sum_step h350 (by decide +kernel : part 134 350 25=271623418862)
  have h400 : sum 134 400=409306216516589 := sum_step h375 (by decide +kernel : part 134 375 25=36781641302)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row135 : strongRow 135=true := by
  have h0 : sum 135 0=0 := rfl
  have h25 : sum 135 25=113952319227524 := sum_step h0 (by decide +kernel : part 135 0 25=113952319227524)
  have h50 : sum 135 50=212074792513775 := sum_step h25 (by decide +kernel : part 135 25 25=98122473286251)
  have h75 : sum 135 75=288860606201780 := sum_step h50 (by decide +kernel : part 135 50 25=76785813688005)
  have h100 : sum 135 100=343025304324665 := sum_step h75 (by decide +kernel : part 135 75 25=54164698122885)
  have h125 : sum 135 125=376929153956322 := sum_step h100 (by decide +kernel : part 135 100 25=33903849631657)
  have h150 : sum 135 150=395159338055342 := sum_step h125 (by decide +kernel : part 135 125 25=18230184099020)
  have h175 : sum 135 175=403052453081985 := sum_step h150 (by decide +kernel : part 135 150 25=7893115026643)
  have h200 : sum 135 200=405413445636547 := sum_step h175 (by decide +kernel : part 135 175 25=2360992554562)
  have h225 : sum 135 225=405696401922671 := sum_step h200 (by decide +kernel : part 135 200 25=282956286124)
  have h250 : sum 135 250=405985253156329 := sum_step h225 (by decide +kernel : part 135 225 25=288851233658)
  have h275 : sum 135 275=406911021017918 := sum_step h250 (by decide +kernel : part 135 250 25=925767861589)
  have h300 : sum 135 300=408187366195745 := sum_step h275 (by decide +kernel : part 135 275 25=1276345177827)
  have h325 : sum 135 325=409332474117386 := sum_step h300 (by decide +kernel : part 135 300 25=1145107921641)
  have h350 : sum 135 350=410042029772215 := sum_step h325 (by decide +kernel : part 135 325 25=709555654829)
  have h375 : sum 135 375=410313473657581 := sum_step h350 (by decide +kernel : part 135 350 25=271443885366)
  have h400 : sum 135 400=410349960677442 := sum_step h375 (by decide +kernel : part 135 375 25=36487019861)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row136 : strongRow 136=true := by
  have h0 : sum 136 0=0 := rfl
  have h25 : sum 136 25=114471169722565 := sum_step h0 (by decide +kernel : part 136 0 25=114471169722565)
  have h50 : sum 136 50=213017761619979 := sum_step h25 (by decide +kernel : part 136 25 25=98546591897414)
  have h75 : sum 136 75=290039578680602 := sum_step h50 (by decide +kernel : part 136 50 25=77021817060623)
  have h100 : sum 136 100=344283253593376 := sum_step h75 (by decide +kernel : part 136 75 25=54243674912774)
  have h125 : sum 136 125=378159617893948 := sum_step h100 (by decide +kernel : part 136 100 25=33876364300572)
  have h150 : sum 136 150=396301614418860 := sum_step h125 (by decide +kernel : part 136 125 25=18141996524912)
  have h175 : sum 136 175=404101133490307 := sum_step h150 (by decide +kernel : part 136 150 25=7799519071447)
  have h200 : sum 136 200=406397538105135 := sum_step h175 (by decide +kernel : part 136 175 25=2296404614828)
  have h225 : sum 136 225=406663105917814 := sum_step h200 (by decide +kernel : part 136 200 25=265567812679)
  have h250 : sum 136 250=406973742961515 := sum_step h225 (by decide +kernel : part 136 225 25=310637043701)
  have h275 : sum 136 275=407932290037746 := sum_step h250 (by decide +kernel : part 136 250 25=958547076231)
  have h300 : sum 136 300=409236968231714 := sum_step h275 (by decide +kernel : part 136 275 25=1304678193968)
  have h325 : sum 136 325=410396518210116 := sum_step h300 (by decide +kernel : part 136 300 25=1159549978402)
  have h350 : sum 136 350=411110220426918 := sum_step h325 (by decide +kernel : part 136 325 25=713702216802)
  have h375 : sum 136 375=411381379780835 := sum_step h350 (by decide +kernel : part 136 350 25=271159353917)
  have h400 : sum 136 400=411417567431791 := sum_step h375 (by decide +kernel : part 136 375 25=36187650956)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row137 : strongRow 137=true := by
  have h0 : sum 137 0=0 := rfl
  have h25 : sum 137 25=114988825286674 := sum_step h0 (by decide +kernel : part 137 0 25=114988825286674)
  have h50 : sum 137 50=213945774766212 := sum_step h25 (by decide +kernel : part 137 25 25=98956949479538)
  have h75 : sum 137 75=291223052278949 := sum_step h50 (by decide +kernel : part 137 50 25=77277277512737)
  have h100 : sum 137 100=345566449041200 := sum_step h75 (by decide +kernel : part 137 75 25=54343396762251)
  have h125 : sum 137 125=379405923541446 := sum_step h100 (by decide +kernel : part 137 100 25=33839474500246)
  have h150 : sum 137 150=397452662827666 := sum_step h125 (by decide +kernel : part 137 125 25=18046739286220)
  have h175 : sum 137 175=405158576844617 := sum_step h150 (by decide +kernel : part 137 150 25=7705914016951)
  have h200 : sum 137 200=407395866854506 := sum_step h175 (by decide +kernel : part 137 175 25=2237290009889)
  have h225 : sum 137 225=407642596816053 := sum_step h200 (by decide +kernel : part 137 200 25=246729961547)
  have h250 : sum 137 250=407975903463986 := sum_step h225 (by decide +kernel : part 137 225 25=333306647933)
  have h275 : sum 137 275=408967692100187 := sum_step h250 (by decide +kernel : part 137 250 25=991788636201)
  have h300 : sum 137 300=410299560966468 := sum_step h275 (by decide +kernel : part 137 275 25=1331868866281)
  have h325 : sum 137 325=411473970563825 := sum_step h300 (by decide +kernel : part 137 300 25=1174409597357)
  have h350 : sum 137 350=412191603749200 := sum_step h325 (by decide +kernel : part 137 325 25=717633185375)
  have h375 : sum 137 375=412462354253958 := sum_step h350 (by decide +kernel : part 137 350 25=270750504758)
  have h400 : sum 137 400=412498247505726 := sum_step h375 (by decide +kernel : part 137 375 25=35893251768)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows132 : rows 132 6=true := by
  change ((((((true && strongRow 132) && strongRow 133) && strongRow 134) && strongRow 135) && strongRow 136) && strongRow 137) = true
  simp only [row132,row133,row134,row135,row136,row137,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
