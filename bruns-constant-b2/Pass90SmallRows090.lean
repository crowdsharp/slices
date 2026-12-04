import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row90 : strongRow 90=true := by
  have h0 : sum 90 0=0 := rfl
  have h25 : sum 90 25=91675924041573 := sum_step h0 (by decide +kernel : part 90 0 25=91675924041573)
  have h50 : sum 90 50=171861302978353 := sum_step h25 (by decide +kernel : part 90 25 25=80185378936780)
  have h75 : sum 90 75=237114253847000 := sum_step h50 (by decide +kernel : part 90 50 25=65252950868647)
  have h100 : sum 90 100=286335700744189 := sum_step h75 (by decide +kernel : part 90 75 25=49221446897189)
  have h125 : sum 90 125=320478313288643 := sum_step h100 (by decide +kernel : part 90 100 25=34142612544454)
  have h150 : sum 90 150=341939622403984 := sum_step h125 (by decide +kernel : part 90 125 25=21461309115341)
  have h175 : sum 90 175=353855076399123 := sum_step h150 (by decide +kernel : part 90 150 25=11915453995139)
  have h200 : sum 90 200=359434516922408 := sum_step h175 (by decide +kernel : part 90 175 25=5579440523285)
  have h225 : sum 90 225=361429708443721 := sum_step h200 (by decide +kernel : part 90 200 25=1995191521313)
  have h250 : sum 90 250=361846098806054 := sum_step h225 (by decide +kernel : part 90 225 25=416390362333)
  have h275 : sum 90 275=361890663872826 := sum_step h250 (by decide +kernel : part 90 250 25=44565066772)
  have h300 : sum 90 300=362120207050545 := sum_step h275 (by decide +kernel : part 90 275 25=229543177719)
  have h325 : sum 90 325=362515559710365 := sum_step h300 (by decide +kernel : part 90 300 25=395352659820)
  have h350 : sum 90 350=362881831481415 := sum_step h325 (by decide +kernel : part 90 325 25=366271771050)
  have h375 : sum 90 375=363075491809217 := sum_step h350 (by decide +kernel : part 90 350 25=193660327802)
  have h400 : sum 90 400=363110141469130 := sum_step h375 (by decide +kernel : part 90 375 25=34649659913)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row91 : strongRow 91=true := by
  have h0 : sum 91 0=0 := rfl
  have h25 : sum 91 25=92148820865749 := sum_step h0 (by decide +kernel : part 91 0 25=92148820865749)
  have h50 : sum 91 50=172727720685832 := sum_step h25 (by decide +kernel : part 91 25 25=80578899820083)
  have h75 : sum 91 75=238251056287617 := sum_step h50 (by decide +kernel : part 91 50 25=65523335601785)
  have h100 : sum 91 100=287611536008824 := sum_step h75 (by decide +kernel : part 91 75 25=49360479721207)
  have h125 : sum 91 125=321782059608049 := sum_step h100 (by decide +kernel : part 91 100 25=34170523599225)
  have h150 : sum 91 150=343202215572299 := sum_step h125 (by decide +kernel : part 91 125 25=21420155964250)
  have h175 : sum 91 175=355040060956590 := sum_step h150 (by decide +kernel : part 91 150 25=11837845384291)
  have h200 : sum 91 200=360546570991573 := sum_step h175 (by decide +kernel : part 91 175 25=5506510034983)
  have h225 : sum 91 225=362491658700157 := sum_step h200 (by decide +kernel : part 91 200 25=1945087708584)
  have h250 : sum 91 250=362884516954442 := sum_step h225 (by decide +kernel : part 91 225 25=392858254285)
  have h275 : sum 91 275=362931605785297 := sum_step h250 (by decide +kernel : part 91 250 25=47088830855)
  have h300 : sum 91 300=363176199609802 := sum_step h275 (by decide +kernel : part 91 275 25=244593824505)
  have h325 : sum 91 325=363586868119511 := sum_step h300 (by decide +kernel : part 91 300 25=410668509709)
  have h350 : sum 91 350=363962390603135 := sum_step h325 (by decide +kernel : part 91 325 25=375522483624)
  have h375 : sum 91 375=364159271696382 := sum_step h350 (by decide +kernel : part 91 350 25=196881093247)
  have h400 : sum 91 400=364194280321251 := sum_step h375 (by decide +kernel : part 91 375 25=35008624869)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row92 : strongRow 92=true := by
  have h0 : sum 92 0=0 := rfl
  have h25 : sum 92 25=92616468655263 := sum_step h0 (by decide +kernel : part 92 0 25=92616468655263)
  have h50 : sum 92 50=173573522158965 := sum_step h25 (by decide +kernel : part 92 25 25=80957053503702)
  have h75 : sum 92 75=239346167345952 := sum_step h50 (by decide +kernel : part 92 50 25=65772645186987)
  have h100 : sum 92 100=288827656805568 := sum_step h75 (by decide +kernel : part 92 75 25=49481489459616)
  have h125 : sum 92 125=323008575654038 := sum_step h100 (by decide +kernel : part 92 100 25=34180918848470)
  have h150 : sum 92 150=344363789252077 := sum_step h125 (by decide +kernel : part 92 125 25=21355213598039)
  have h175 : sum 92 175=356116340578948 := sum_step h150 (by decide +kernel : part 92 150 25=11752551326871)
  have h200 : sum 92 200=361540458917473 := sum_step h175 (by decide +kernel : part 92 175 25=5424118338525)
  have h225 : sum 92 225=363429978496238 := sum_step h200 (by decide +kernel : part 92 200 25=1889519578765)
  have h250 : sum 92 250=363798662309825 := sum_step h225 (by decide +kernel : part 92 225 25=368683813587)
  have h275 : sum 92 275=363849111911302 := sum_step h250 (by decide +kernel : part 92 250 25=50449601477)
  have h300 : sum 92 300=364110393194546 := sum_step h275 (by decide +kernel : part 92 275 25=261281283244)
  have h325 : sum 92 325=364536924081334 := sum_step h300 (by decide +kernel : part 92 300 25=426530886788)
  have h350 : sum 92 350=364922112731833 := sum_step h325 (by decide +kernel : part 92 325 25=385188650499)
  have h375 : sum 92 375=365122306653641 := sum_step h350 (by decide +kernel : part 92 350 25=200193921808)
  have h400 : sum 92 400=365157670367013 := sum_step h375 (by decide +kernel : part 92 375 25=35363713372)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row93 : strongRow 93=true := by
  have h0 : sum 93 0=0 := rfl
  have h25 : sum 93 25=93091190603253 := sum_step h0 (by decide +kernel : part 93 0 25=93091190603253)
  have h50 : sum 93 50=174445723053277 := sum_step h25 (by decide +kernel : part 93 25 25=81354532450024)
  have h75 : sum 93 75=240493180640592 := sum_step h50 (by decide +kernel : part 93 50 25=66047457587315)
  have h100 : sum 93 100=290117590910623 := sum_step h75 (by decide +kernel : part 93 75 25=49624410270031)
  have h125 : sum 93 125=324329486825767 := sum_step h100 (by decide +kernel : part 93 100 25=34211895915144)
  have h150 : sum 93 150=345646157006559 := sum_step h125 (by decide +kernel : part 93 125 25=21316670180792)
  have h175 : sum 93 175=357326303999634 := sum_step h150 (by decide +kernel : part 93 150 25=11680146993075)
  have h200 : sum 93 200=362677057857443 := sum_step h175 (by decide +kernel : part 93 175 25=5350753857809)
  have h225 : sum 93 225=364518567090945 := sum_step h200 (by decide +kernel : part 93 200 25=1841509233502)
  have h250 : sum 93 250=364865681465427 := sum_step h225 (by decide +kernel : part 93 225 25=347114374482)
  have h275 : sum 93 275=364920471865744 := sum_step h250 (by decide +kernel : part 93 250 25=54790400317)
  have h300 : sum 93 300=365197733484339 := sum_step h275 (by decide +kernel : part 93 275 25=277261618595)
  have h325 : sum 93 325=365639559182510 := sum_step h300 (by decide +kernel : part 93 300 25=441825698171)
  have h350 : sum 93 350=366033917588245 := sum_step h325 (by decide +kernel : part 93 325 25=394358405735)
  have h375 : sum 93 375=366237231655721 := sum_step h350 (by decide +kernel : part 93 350 25=203314067476)
  have h400 : sum 93 400=366272920300748 := sum_step h375 (by decide +kernel : part 93 375 25=35688645027)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row94 : strongRow 94=true := by
  have h0 : sum 94 0=0 := rfl
  have h25 : sum 94 25=93565255961266 := sum_step h0 (by decide +kernel : part 94 0 25=93565255961266)
  have h50 : sum 94 50=175307016202222 := sum_step h25 (by decide +kernel : part 94 25 25=81741760240956)
  have h75 : sum 94 75=241613451652868 := sum_step h50 (by decide +kernel : part 94 50 25=66306435450646)
  have h100 : sum 94 100=291368455096476 := sum_step h75 (by decide +kernel : part 94 75 25=49755003443608)
  have h125 : sum 94 125=325599226070445 := sum_step h100 (by decide +kernel : part 94 100 25=34230770973969)
  have h150 : sum 94 150=346862251066114 := sum_step h125 (by decide +kernel : part 94 125 25=21263024995669)
  have h175 : sum 94 175=358459110763859 := sum_step h150 (by decide +kernel : part 94 150 25=11596859697745)
  have h200 : sum 94 200=363734516306959 := sum_step h175 (by decide +kernel : part 94 175 25=5275405543100)
  have h225 : sum 94 225=365523809873426 := sum_step h200 (by decide +kernel : part 94 200 25=1789293566467)
  have h250 : sum 94 250=365849041997345 := sum_step h225 (by decide +kernel : part 94 225 25=325232123919)
  have h275 : sum 94 275=365909183760964 := sum_step h250 (by decide +kernel : part 94 250 25=60141763619)
  have h300 : sum 94 300=366203485492360 := sum_step h275 (by decide +kernel : part 94 275 25=294301731396)
  have h325 : sum 94 325=366661334191181 := sum_step h300 (by decide +kernel : part 94 300 25=457848698821)
  have h350 : sum 94 350=367065004084693 := sum_step h325 (by decide +kernel : part 94 325 25=403669893512)
  have h375 : sum 94 375=367271460026827 := sum_step h350 (by decide +kernel : part 94 350 25=206455942134)
  have h400 : sum 94 400=367307474605467 := sum_step h375 (by decide +kernel : part 94 375 25=36014578640)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row95 : strongRow 95=true := by
  have h0 : sum 95 0=0 := rfl
  have h25 : sum 95 25=94037427553892 := sum_step h0 (by decide +kernel : part 95 0 25=94037427553892)
  have h50 : sum 95 50=176165388885089 := sum_step h25 (by decide +kernel : part 95 25 25=82127961331197)
  have h75 : sum 95 75=242735893987552 := sum_step h50 (by decide +kernel : part 95 50 25=66570505102463)
  have h100 : sum 95 100=292614694970735 := sum_step h75 (by decide +kernel : part 95 75 25=49878800983183)
  have h125 : sum 95 125=326862870956995 := sum_step h100 (by decide +kernel : part 95 100 25=34248175986260)
  have h150 : sum 95 150=348066589352192 := sum_step h125 (by decide +kernel : part 95 125 25=21203718395197)
  have h175 : sum 95 175=359580364615812 := sum_step h150 (by decide +kernel : part 95 150 25=11513775263620)
  have h200 : sum 95 200=364778276144198 := sum_step h175 (by decide +kernel : part 95 175 25=5197911528386)
  have h225 : sum 95 225=366516556646165 := sum_step h200 (by decide +kernel : part 95 200 25=1738280501967)
  have h250 : sum 95 250=366820979036981 := sum_step h225 (by decide +kernel : part 95 225 25=304422390816)
  have h275 : sum 95 275=366887373323239 := sum_step h250 (by decide +kernel : part 95 250 25=66394286258)
  have h300 : sum 95 300=367199186779331 := sum_step h275 (by decide +kernel : part 95 275 25=311813456092)
  have h325 : sum 95 325=367673247853103 := sum_step h300 (by decide +kernel : part 95 300 25=474061073772)
  have h350 : sum 95 350=368086362842656 := sum_step h325 (by decide +kernel : part 95 325 25=413114989553)
  have h375 : sum 95 375=368295925319339 := sum_step h350 (by decide +kernel : part 95 350 25=209562476683)
  have h400 : sum 95 400=368332251256356 := sum_step h375 (by decide +kernel : part 95 375 25=36325937017)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows90 : rows 90 6=true := by
  change ((((((true && strongRow 90) && strongRow 91) && strongRow 92) && strongRow 93) && strongRow 94) && strongRow 95) = true
  simp only [row90,row91,row92,row93,row94,row95,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
