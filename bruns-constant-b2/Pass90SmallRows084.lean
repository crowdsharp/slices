import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row84 : strongRow 84=true := by
  have h0 : sum 84 0=0 := rfl
  have h25 : sum 84 25=88881601942394 := sum_step h0 (by decide +kernel : part 84 0 25=88881601942394)
  have h50 : sum 84 50=166761262463390 := sum_step h25 (by decide +kernel : part 84 25 25=77879660520996)
  have h75 : sum 84 75=230430081798710 := sum_step h50 (by decide +kernel : part 84 50 25=63668819335320)
  have h100 : sum 84 100=278842912328844 := sum_step h75 (by decide +kernel : part 84 75 25=48412830530134)
  have h125 : sum 84 125=312823184588948 := sum_step h100 (by decide +kernel : part 84 100 25=33980272260104)
  have h150 : sum 84 150=334557048977437 := sum_step h125 (by decide +kernel : part 84 125 25=21733864388489)
  have h175 : sum 84 175=346938871512232 := sum_step h150 (by decide +kernel : part 84 150 25=12381822534795)
  have h200 : sum 84 200=352977009470543 := sum_step h175 (by decide +kernel : part 84 175 25=6038137958311)
  have h225 : sum 84 225=355299245118254 := sum_step h200 (by decide +kernel : part 84 200 25=2322235647711)
  have h250 : sum 84 250=355874289664847 := sum_step h225 (by decide +kernel : part 84 225 25=575044546593)
  have h275 : sum 84 275=355923826833214 := sum_step h250 (by decide +kernel : part 84 250 25=49537168367)
  have h300 : sum 84 300=356070288816867 := sum_step h275 (by decide +kernel : part 84 275 25=146461983653)
  have h325 : sum 84 325=356377668272288 := sum_step h300 (by decide +kernel : part 84 300 25=307379455421)
  have h350 : sum 84 350=356687922778109 := sum_step h325 (by decide +kernel : part 84 325 25=310254505821)
  have h375 : sum 84 375=356861096133853 := sum_step h350 (by decide +kernel : part 84 350 25=173173355744)
  have h400 : sum 84 400=356893326203350 := sum_step h375 (by decide +kernel : part 84 375 25=32230069497)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row85 : strongRow 85=true := by
  have h0 : sum 85 0=0 := rfl
  have h25 : sum 85 25=89345531467416 := sum_step h0 (by decide +kernel : part 85 0 25=89345531467416)
  have h50 : sum 85 50=167606384211754 := sum_step h25 (by decide +kernel : part 85 25 25=78260852744338)
  have h75 : sum 85 75=231545918647341 := sum_step h50 (by decide +kernel : part 85 50 25=63939534435587)
  have h100 : sum 85 100=280097676672237 := sum_step h75 (by decide +kernel : part 85 75 25=48551758024896)
  have h125 : sum 85 125=314113245127535 := sum_step h100 (by decide +kernel : part 85 100 25=34015568455298)
  have h150 : sum 85 150=335803725649480 := sum_step h125 (by decide +kernel : part 85 125 25=21690480521945)
  have h175 : sum 85 175=348112034285829 := sum_step h150 (by decide +kernel : part 85 150 25=12308308636349)
  have h200 : sum 85 200=354075087220331 := sum_step h175 (by decide +kernel : part 85 175 25=5963052934502)
  have h225 : sum 85 225=356342347354843 := sum_step h200 (by decide +kernel : part 85 200 25=2267260134512)
  have h250 : sum 85 250=356889788615918 := sum_step h225 (by decide +kernel : part 85 225 25=547441261075)
  have h275 : sum 85 275=356936174214278 := sum_step h250 (by decide +kernel : part 85 250 25=46385598360)
  have h300 : sum 85 300=357095089509244 := sum_step h275 (by decide +kernel : part 85 275 25=158915294966)
  have h325 : sum 85 325=357416488223843 := sum_step h300 (by decide +kernel : part 85 300 25=321398714599)
  have h350 : sum 85 350=357735964356261 := sum_step h325 (by decide +kernel : part 85 325 25=319476132418)
  have h375 : sum 85 375=357912600450697 := sum_step h350 (by decide +kernel : part 85 350 25=176636094436)
  have h400 : sum 85 400=357945263799861 := sum_step h375 (by decide +kernel : part 85 375 25=32663349164)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row86 : strongRow 86=true := by
  have h0 : sum 86 0=0 := rfl
  have h25 : sum 86 25=89811877549367 := sum_step h0 (by decide +kernel : part 86 0 25=89811877549367)
  have h50 : sum 86 50=168460187702318 := sum_step h25 (by decide +kernel : part 86 25 25=78648310152951)
  have h75 : sum 86 75=232660791692567 := sum_step h50 (by decide +kernel : part 86 50 25=64200603990249)
  have h100 : sum 86 100=281356086934149 := sum_step h75 (by decide +kernel : part 86 75 25=48695295241582)
  have h125 : sum 86 125=315395559138094 := sum_step h100 (by decide +kernel : part 86 100 25=34039472203945)
  have h150 : sum 86 150=337051090821052 := sum_step h125 (by decide +kernel : part 86 125 25=21655531682958)
  have h175 : sum 86 175=349284133664059 := sum_step h150 (by decide +kernel : part 86 150 25=12233042843007)
  have h200 : sum 86 200=355170205383334 := sum_step h175 (by decide +kernel : part 86 175 25=5886071719275)
  have h225 : sum 86 225=357384737426527 := sum_step h200 (by decide +kernel : part 86 200 25=2214532043193)
  have h250 : sum 86 250=357903901672283 := sum_step h225 (by decide +kernel : part 86 225 25=519164245756)
  have h275 : sum 86 275=357948220951569 := sum_step h250 (by decide +kernel : part 86 250 25=44319279286)
  have h300 : sum 86 300=358120036226012 := sum_step h275 (by decide +kernel : part 86 275 25=171815274443)
  have h325 : sum 86 325=358455849714864 := sum_step h300 (by decide +kernel : part 86 300 25=335813488852)
  have h350 : sum 86 350=358784474164615 := sum_step h325 (by decide +kernel : part 86 325 25=328624449751)
  have h375 : sum 86 375=358964588062539 := sum_step h350 (by decide +kernel : part 86 350 25=180113897924)
  have h400 : sum 86 400=358997663920016 := sum_step h375 (by decide +kernel : part 86 375 25=33075857477)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row87 : strongRow 87=true := by
  have h0 : sum 87 0=0 := rfl
  have h25 : sum 87 25=90272123822571 := sum_step h0 (by decide +kernel : part 87 0 25=90272123822571)
  have h50 : sum 87 50=169305871269416 := sum_step h25 (by decide +kernel : part 87 25 25=79033747446845)
  have h75 : sum 87 75=233787860026140 := sum_step h50 (by decide +kernel : part 87 50 25=64481988756724)
  have h100 : sum 87 100=282603660939794 := sum_step h75 (by decide +kernel : part 87 75 25=48815800913654)
  have h125 : sum 87 125=316675812287868 := sum_step h100 (by decide +kernel : part 87 100 25=34072151348074)
  have h150 : sum 87 150=338289339604737 := sum_step h125 (by decide +kernel : part 87 125 25=21613527316869)
  have h175 : sum 87 175=350445295011287 := sum_step h150 (by decide +kernel : part 87 150 25=12155955406550)
  have h200 : sum 87 200=356253173413795 := sum_step h175 (by decide +kernel : part 87 175 25=5807878402508)
  have h225 : sum 87 225=358413302589878 := sum_step h200 (by decide +kernel : part 87 200 25=2160129176083)
  have h250 : sum 87 250=358907042195047 := sum_step h225 (by decide +kernel : part 87 225 25=493739605169)
  have h275 : sum 87 275=358949830336823 := sum_step h250 (by decide +kernel : part 87 250 25=42788141776)
  have h300 : sum 87 300=359135109003439 := sum_step h275 (by decide +kernel : part 87 275 25=185278666616)
  have h325 : sum 87 325=359485051073129 := sum_step h300 (by decide +kernel : part 87 300 25=349942069690)
  have h350 : sum 87 350=359823317415236 := sum_step h325 (by decide +kernel : part 87 325 25=338266342107)
  have h375 : sum 87 375=360006851483962 := sum_step h350 (by decide +kernel : part 87 350 25=183534068726)
  have h400 : sum 87 400=360040328822428 := sum_step h375 (by decide +kernel : part 87 375 25=33477338466)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row88 : strongRow 88=true := by
  have h0 : sum 88 0=0 := rfl
  have h25 : sum 88 25=90740567606174 := sum_step h0 (by decide +kernel : part 88 0 25=90740567606174)
  have h50 : sum 88 50=170157090936415 := sum_step h25 (by decide +kernel : part 88 25 25=79416523330241)
  have h75 : sum 88 75=234889454243363 := sum_step h50 (by decide +kernel : part 88 50 25=64732363306948)
  have h100 : sum 88 100=283852489287130 := sum_step h75 (by decide +kernel : part 88 75 25=48963035043767)
  have h125 : sum 88 125=317945959264497 := sum_step h100 (by decide +kernel : part 88 100 25=34093469977367)
  have h150 : sum 88 150=339504564261425 := sum_step h125 (by decide +kernel : part 88 125 25=21558604996928)
  have h175 : sum 88 175=351583876389564 := sum_step h150 (by decide +kernel : part 88 150 25=12079312128139)
  have h200 : sum 88 200=357318371509057 := sum_step h175 (by decide +kernel : part 88 175 25=5734495119493)
  have h225 : sum 88 225=359421033874486 := sum_step h200 (by decide +kernel : part 88 200 25=2102662365429)
  have h250 : sum 88 250=359887899861918 := sum_step h225 (by decide +kernel : part 88 225 25=466865987432)
  have h275 : sum 88 275=359930421709408 := sum_step h250 (by decide +kernel : part 88 250 25=42521847490)
  have h300 : sum 88 300=360130000711755 := sum_step h275 (by decide +kernel : part 88 275 25=199579002347)
  have h325 : sum 88 325=360495170910348 := sum_step h300 (by decide +kernel : part 88 300 25=365170198593)
  have h350 : sum 88 350=360842628284119 := sum_step h325 (by decide +kernel : part 88 325 25=347457373771)
  have h375 : sum 88 375=361029539022751 := sum_step h350 (by decide +kernel : part 88 350 25=186910738632)
  have h400 : sum 88 400=361063426332400 := sum_step h375 (by decide +kernel : part 88 375 25=33887309649)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row89 : strongRow 89=true := by
  have h0 : sum 89 0=0 := rfl
  have h25 : sum 89 25=91211423156826 := sum_step h0 (by decide +kernel : part 89 0 25=91211423156826)
  have h50 : sum 89 50=171016506607357 := sum_step h25 (by decide +kernel : part 89 25 25=79805083450531)
  have h75 : sum 89 75=236009436537070 := sum_step h50 (by decide +kernel : part 89 50 25=64992929929713)
  have h100 : sum 89 100=285107781983460 := sum_step h75 (by decide +kernel : part 89 75 25=49098345446390)
  have h125 : sum 89 125=319236856931248 := sum_step h100 (by decide +kernel : part 89 100 25=34129074947788)
  have h150 : sum 89 150=340747229321752 := sum_step h125 (by decide +kernel : part 89 125 25=21510372390504)
  have h175 : sum 89 175=352746512624115 := sum_step h150 (by decide +kernel : part 89 150 25=11999283302363)
  have h200 : sum 89 200=358406150138765 := sum_step h175 (by decide +kernel : part 89 175 25=5659637514650)
  have h225 : sum 89 225=360456874129741 := sum_step h200 (by decide +kernel : part 89 200 25=2050723990976)
  have h250 : sum 89 250=360898285696566 := sum_step h225 (by decide +kernel : part 89 225 25=441411566825)
  have h275 : sum 89 275=360941329186836 := sum_step h250 (by decide +kernel : part 89 250 25=43043490270)
  have h300 : sum 89 300=361155550295203 := sum_step h275 (by decide +kernel : part 89 275 25=214221108367)
  have h325 : sum 89 325=361535613912653 := sum_step h300 (by decide +kernel : part 89 300 25=380063617450)
  have h350 : sum 89 350=361892319751412 := sum_step h325 (by decide +kernel : part 89 325 25=356705838759)
  have h375 : sum 89 375=362082580498918 := sum_step h350 (by decide +kernel : part 89 350 25=190260747506)
  have h400 : sum 89 400=362116850659431 := sum_step h375 (by decide +kernel : part 89 375 25=34270160513)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows84 : rows 84 6=true := by
  change ((((((true && strongRow 84) && strongRow 85) && strongRow 86) && strongRow 87) && strongRow 88) && strongRow 89) = true
  simp only [row84,row85,row86,row87,row88,row89,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
