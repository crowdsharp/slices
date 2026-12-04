import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row24 : strongRow 24=true := by
  have h0 : sum 24 0=0 := rfl
  have h25 : sum 24 25=63227416278830 := sum_step h0 (by decide +kernel : part 24 0 25=63227416278830)
  have h50 : sum 24 50=119343889662812 := sum_step h25 (by decide +kernel : part 24 25 25=56116473383982)
  have h75 : sum 24 75=167017452392344 := sum_step h50 (by decide +kernel : part 24 50 25=47673562729532)
  have h100 : sum 24 100=205744214330280 := sum_step h75 (by decide +kernel : part 24 75 25=38726761937936)
  have h125 : sum 24 125=235731013209393 := sum_step h100 (by decide +kernel : part 24 100 25=29986798879113)
  have h150 : sum 24 150=257769551390180 := sum_step h125 (by decide +kernel : part 24 125 25=22038538180787)
  have h175 : sum 24 175=273021425155801 := sum_step h150 (by decide +kernel : part 24 150 25=15251873765621)
  have h200 : sum 24 200=282861892556070 := sum_step h175 (by decide +kernel : part 24 175 25=9840467400269)
  have h225 : sum 24 225=288682484923142 := sum_step h200 (by decide +kernel : part 24 200 25=5820592367072)
  have h250 : sum 24 250=291764410045591 := sum_step h225 (by decide +kernel : part 24 225 25=3081925122449)
  have h275 : sum 24 275=293162937344813 := sum_step h250 (by decide +kernel : part 24 250 25=1398527299222)
  have h300 : sum 24 300=293667230764003 := sum_step h275 (by decide +kernel : part 24 275 25=504293419190)
  have h325 : sum 24 325=293788697290030 := sum_step h300 (by decide +kernel : part 24 300 25=121466526027)
  have h350 : sum 24 350=293800318965361 := sum_step h325 (by decide +kernel : part 24 325 25=11621675331)
  have h375 : sum 24 375=293804462740389 := sum_step h350 (by decide +kernel : part 24 350 25=4143775028)
  have h400 : sum 24 400=293807257731453 := sum_step h375 (by decide +kernel : part 24 375 25=2794991064)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row25 : strongRow 25=true := by
  have h0 : sum 25 0=0 := rfl
  have h25 : sum 25 25=63621419085252 := sum_step h0 (by decide +kernel : part 25 0 25=63621419085252)
  have h50 : sum 25 50=120076557178747 := sum_step h25 (by decide +kernel : part 25 25 25=56455138093495)
  have h75 : sum 25 75=168016173077802 := sum_step h50 (by decide +kernel : part 25 50 25=47939615899055)
  have h100 : sum 25 100=206920403860027 := sum_step h75 (by decide +kernel : part 25 75 25=38904230782225)
  have h125 : sum 25 125=237009294550126 := sum_step h100 (by decide +kernel : part 25 100 25=30088890690099)
  have h150 : sum 25 150=259076125435818 := sum_step h125 (by decide +kernel : part 25 125 25=22066830885692)
  have h175 : sum 25 175=274313694912692 := sum_step h150 (by decide +kernel : part 25 150 25=15237569476874)
  have h200 : sum 25 200=284110081517574 := sum_step h175 (by decide +kernel : part 25 175 25=9796386604882)
  have h225 : sum 25 225=289879563808131 := sum_step h200 (by decide +kernel : part 25 200 25=5769482290557)
  have h250 : sum 25 250=292914018830860 := sum_step h225 (by decide +kernel : part 25 225 25=3034455022729)
  have h275 : sum 25 275=294278346834597 := sum_step h250 (by decide +kernel : part 25 250 25=1364328003737)
  have h300 : sum 25 300=294762421635882 := sum_step h275 (by decide +kernel : part 25 275 25=484074801285)
  have h325 : sum 25 325=294875249182930 := sum_step h300 (by decide +kernel : part 25 300 25=112827547048)
  have h350 : sum 25 350=294885064093413 := sum_step h325 (by decide +kernel : part 25 325 25=9814910483)
  have h375 : sum 25 375=294890085531756 := sum_step h350 (by decide +kernel : part 25 350 25=5021438343)
  have h400 : sum 25 400=294893174436221 := sum_step h375 (by decide +kernel : part 25 375 25=3088904465)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row26 : strongRow 26=true := by
  have h0 : sum 26 0=0 := rfl
  have h25 : sum 26 25=64015432038644 := sum_step h0 (by decide +kernel : part 26 0 25=64015432038644)
  have h50 : sum 26 50=120812958666050 := sum_step h25 (by decide +kernel : part 26 25 25=56797526627406)
  have h75 : sum 26 75=169021691023031 := sum_step h50 (by decide +kernel : part 26 50 25=48208732356981)
  have h100 : sum 26 100=208106104616590 := sum_step h75 (by decide +kernel : part 26 75 25=39084413593559)
  have h125 : sum 26 125=238293002315640 := sum_step h100 (by decide +kernel : part 26 100 25=30186897699050)
  have h150 : sum 26 150=260392785225226 := sum_step h125 (by decide +kernel : part 26 125 25=22099782909586)
  have h175 : sum 26 175=275612492996984 := sum_step h150 (by decide +kernel : part 26 150 25=15219707771758)
  have h200 : sum 26 200=285368185023604 := sum_step h175 (by decide +kernel : part 26 175 25=9755692026620)
  have h225 : sum 26 225=291085897962620 := sum_step h200 (by decide +kernel : part 26 200 25=5717712939016)
  have h250 : sum 26 250=294073849475003 := sum_step h225 (by decide +kernel : part 26 225 25=2987951512383)
  have h275 : sum 26 275=295404995591149 := sum_step h250 (by decide +kernel : part 26 250 25=1331146116146)
  have h300 : sum 26 300=295868921322150 := sum_step h275 (by decide +kernel : part 26 275 25=463925731001)
  have h325 : sum 26 325=295973363352695 := sum_step h300 (by decide +kernel : part 26 300 25=104442030545)
  have h350 : sum 26 350=295981628277884 := sum_step h325 (by decide +kernel : part 26 325 25=8264925189)
  have h375 : sum 26 375=295987620939294 := sum_step h350 (by decide +kernel : part 26 350 25=5992661410)
  have h400 : sum 26 400=295991016285173 := sum_step h375 (by decide +kernel : part 26 375 25=3395345879)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row27 : strongRow 27=true := by
  have h0 : sum 27 0=0 := rfl
  have h25 : sum 27 25=64411190242039 := sum_step h0 (by decide +kernel : part 27 0 25=64411190242039)
  have h50 : sum 27 50=121552808082047 := sum_step h25 (by decide +kernel : part 27 25 25=57141617840008)
  have h75 : sum 27 75=170025267481820 := sum_step h50 (by decide +kernel : part 27 50 25=48472459399773)
  have h100 : sum 27 100=209289339710940 := sum_step h75 (by decide +kernel : part 27 75 25=39264072229120)
  have h125 : sum 27 125=239576424282243 := sum_step h100 (by decide +kernel : part 27 100 25=30287084571303)
  have h150 : sum 27 150=261704942449548 := sum_step h125 (by decide +kernel : part 27 125 25=22128518167305)
  have h175 : sum 27 175=276905264034012 := sum_step h150 (by decide +kernel : part 27 150 25=15200321584464)
  have h200 : sum 27 200=286617243996941 := sum_step h175 (by decide +kernel : part 27 175 25=9711979962929)
  have h225 : sum 27 225=292282994353883 := sum_step h200 (by decide +kernel : part 27 200 25=5665750356942)
  have h250 : sum 27 250=295224037657250 := sum_step h225 (by decide +kernel : part 27 225 25=2941043303367)
  have h275 : sum 27 275=296521228051874 := sum_step h250 (by decide +kernel : part 27 250 25=1297190394624)
  have h300 : sum 27 300=296965799728256 := sum_step h275 (by decide +kernel : part 27 275 25=444571676382)
  have h325 : sum 27 325=297062094435091 := sum_step h300 (by decide +kernel : part 27 300 25=96294706835)
  have h350 : sum 27 350=297069123208899 := sum_step h325 (by decide +kernel : part 27 325 25=7028773808)
  have h375 : sum 27 375=297076171635741 := sum_step h350 (by decide +kernel : part 27 350 25=7048426842)
  have h400 : sum 27 400=297079892190291 := sum_step h375 (by decide +kernel : part 27 375 25=3720554550)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row28 : strongRow 28=true := by
  have h0 : sum 28 0=0 := rfl
  have h25 : sum 28 25=64806142267634 := sum_step h0 (by decide +kernel : part 28 0 25=64806142267634)
  have h50 : sum 28 50=122286884318143 := sum_step h25 (by decide +kernel : part 28 25 25=57480742050509)
  have h75 : sum 28 75=171017858910217 := sum_step h50 (by decide +kernel : part 28 50 25=48730974592074)
  have h100 : sum 28 100=210454650311096 := sum_step h75 (by decide +kernel : part 28 75 25=39436791400879)
  have h125 : sum 28 125=240827922956736 := sum_step h100 (by decide +kernel : part 28 100 25=30373272645640)
  have h150 : sum 28 150=262977900036043 := sum_step h125 (by decide +kernel : part 28 125 25=22149977079307)
  have h175 : sum 28 175=278155057890658 := sum_step h150 (by decide +kernel : part 28 150 25=15177157854615)
  have h200 : sum 28 200=287813981581530 := sum_step h175 (by decide +kernel : part 28 175 25=9658923690872)
  have h225 : sum 28 225=293424039849337 := sum_step h200 (by decide +kernel : part 28 200 25=5610058267807)
  have h250 : sum 28 250=296316105003643 := sum_step h225 (by decide +kernel : part 28 225 25=2892065154306)
  have h275 : sum 28 275=297577748886118 := sum_step h250 (by decide +kernel : part 28 250 25=1261643882475)
  have h300 : sum 28 300=298002409487799 := sum_step h275 (by decide +kernel : part 28 275 25=424660601681)
  have h325 : sum 28 325=298090767678290 := sum_step h300 (by decide +kernel : part 28 300 25=88358190491)
  have h350 : sum 28 350=298096761012298 := sum_step h325 (by decide +kernel : part 28 325 25=5993334008)
  have h375 : sum 28 375=298105001607337 := sum_step h350 (by decide +kernel : part 28 350 25=8240595039)
  have h400 : sum 28 400=298109064710159 := sum_step h375 (by decide +kernel : part 28 375 25=4063102822)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row29 : strongRow 29=true := by
  have h0 : sum 29 0=0 := rfl
  have h25 : sum 29 25=65205063866835 := sum_step h0 (by decide +kernel : part 29 0 25=65205063866835)
  have h50 : sum 29 50=123034519573609 := sum_step h25 (by decide +kernel : part 29 25 25=57829455706774)
  have h75 : sum 29 75=172037691682763 := sum_step h50 (by decide +kernel : part 29 50 25=49003172109154)
  have h100 : sum 29 100=211659506425632 := sum_step h75 (by decide +kernel : part 29 75 25=39621814742869)
  have h125 : sum 29 125=242137651715418 := sum_step h100 (by decide +kernel : part 29 100 25=30478145289786)
  have h150 : sum 29 150=264320060150027 := sum_step h125 (by decide +kernel : part 29 125 25=22182408434609)
  have h175 : sum 29 175=279483449370459 := sum_step h150 (by decide +kernel : part 29 150 25=15163389220432)
  have h200 : sum 29 200=289100816891261 := sum_step h175 (by decide +kernel : part 29 175 25=9617367520802)
  have h225 : sum 29 225=294660751165732 := sum_step h200 (by decide +kernel : part 29 200 25=5559934274471)
  have h250 : sum 29 250=297507868605040 := sum_step h225 (by decide +kernel : part 29 225 25=2847117439308)
  have h275 : sum 29 275=298737539174621 := sum_step h250 (by decide +kernel : part 29 250 25=1229670569581)
  have h300 : sum 29 300=299143764837932 := sum_step h275 (by decide +kernel : part 29 275 25=406225663311)
  have h325 : sum 29 325=299224970512381 := sum_step h300 (by decide +kernel : part 29 300 25=81205674449)
  have h350 : sum 29 350=299230291215311 := sum_step h325 (by decide +kernel : part 29 325 25=5320702930)
  have h375 : sum 29 375=299239758059031 := sum_step h350 (by decide +kernel : part 29 350 25=9466843720)
  have h400 : sum 29 400=299244157662491 := sum_step h375 (by decide +kernel : part 29 375 25=4399603460)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows24 : rows 24 6=true := by
  change ((((((true && strongRow 24) && strongRow 25) && strongRow 26) && strongRow 27) && strongRow 28) && strongRow 29) = true
  simp only [row24,row25,row26,row27,row28,row29,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
