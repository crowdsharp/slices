import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row42 : strongRow 42=true := by
  have h0 : sum 42 0=0 := rfl
  have h25 : sum 42 25=70483477039711 := sum_step h0 (by decide +kernel : part 42 0 25=70483477039711)
  have h50 : sum 42 50=132857618074371 := sum_step h25 (by decide +kernel : part 42 25 25=62374141034660)
  have h75 : sum 42 75=185326976945007 := sum_step h50 (by decide +kernel : part 42 50 25=52469358870636)
  have h100 : sum 42 100=227216047034357 := sum_step h75 (by decide +kernel : part 42 75 25=41889070089350)
  have h125 : sum 42 125=258827927791352 := sum_step h100 (by decide +kernel : part 42 100 25=31611880756995)
  have h150 : sum 42 150=281251547606309 := sum_step h125 (by decide +kernel : part 42 125 25=22423619814957)
  have h175 : sum 42 175=296038520746287 := sum_step h150 (by decide +kernel : part 42 150 25=14786973139978)
  have h200 : sum 42 200=304974436724865 := sum_step h175 (by decide +kernel : part 42 175 25=8935915978578)
  have h225 : sum 42 225=309801508026971 := sum_step h200 (by decide +kernel : part 42 200 25=4827071302106)
  have h250 : sum 42 250=312036082463853 := sum_step h225 (by decide +kernel : part 42 225 25=2234574436882)
  have h275 : sum 42 275=312854430564970 := sum_step h250 (by decide +kernel : part 42 250 25=818348101117)
  have h300 : sum 42 300=313049966711507 := sum_step h275 (by decide +kernel : part 42 275 25=195536146537)
  have h325 : sum 42 325=313066543174811 := sum_step h300 (by decide +kernel : part 42 300 25=16576463304)
  have h350 : sum 42 350=313089937518193 := sum_step h325 (by decide +kernel : part 42 325 25=23394343382)
  have h375 : sum 42 375=313123669868196 := sum_step h350 (by decide +kernel : part 42 350 25=33732350003)
  have h400 : sum 42 400=313133636398513 := sum_step h375 (by decide +kernel : part 42 375 25=9966530317)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row43 : strongRow 43=true := by
  have h0 : sum 43 0=0 := rfl
  have h25 : sum 43 25=70897498030294 := sum_step h0 (by decide +kernel : part 43 0 25=70897498030294)
  have h50 : sum 43 50=133627554725227 := sum_step h25 (by decide +kernel : part 43 25 25=62730056694933)
  have h75 : sum 43 75=186365584350076 := sum_step h50 (by decide +kernel : part 43 50 25=52738029624849)
  have h100 : sum 43 100=228421777885062 := sum_step h75 (by decide +kernel : part 43 75 25=42056193534986)
  have h125 : sum 43 125=260121386571226 := sum_step h100 (by decide +kernel : part 43 100 25=31699608686164)
  have h150 : sum 43 150=282550110817876 := sum_step h125 (by decide +kernel : part 43 125 25=22428724246650)
  have h175 : sum 43 175=297299674077304 := sum_step h150 (by decide +kernel : part 43 150 25=14749563259428)
  have h200 : sum 43 200=306180697186810 := sum_step h175 (by decide +kernel : part 43 175 25=8881023109506)
  have h225 : sum 43 225=310947914233774 := sum_step h200 (by decide +kernel : part 43 200 25=4767217046964)
  have h250 : sum 43 250=313136202610309 := sum_step h225 (by decide +kernel : part 43 225 25=2188288376535)
  have h275 : sum 43 275=313925609435882 := sum_step h250 (by decide +kernel : part 43 250 25=789406825573)
  have h300 : sum 43 300=314107908943997 := sum_step h275 (by decide +kernel : part 43 275 25=182299508115)
  have h325 : sum 43 325=314122465009353 := sum_step h300 (by decide +kernel : part 43 300 25=14556065356)
  have h350 : sum 43 350=314149112555565 := sum_step h325 (by decide +kernel : part 43 325 25=26647546212)
  have h375 : sum 43 375=314185242686894 := sum_step h350 (by decide +kernel : part 43 350 25=36130131329)
  have h400 : sum 43 400=314195707995696 := sum_step h375 (by decide +kernel : part 43 375 25=10465308802)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row44 : strongRow 44=true := by
  have h0 : sum 44 0=0 := rfl
  have h25 : sum 44 25=71310660626831 := sum_step h0 (by decide +kernel : part 44 0 25=71310660626831)
  have h50 : sum 44 50=134390815726424 := sum_step h25 (by decide +kernel : part 44 25 25=63080155099593)
  have h75 : sum 44 75=187387431110010 := sum_step h50 (by decide +kernel : part 44 50 25=52996615383586)
  have h100 : sum 44 100=229606257294388 := sum_step h75 (by decide +kernel : part 44 75 25=42218826184378)
  have h125 : sum 44 125=261373671720092 := sum_step h100 (by decide +kernel : part 44 100 25=31767414425704)
  have h150 : sum 44 150=283803091365693 := sum_step h125 (by decide +kernel : part 44 125 25=22429419645601)
  have h175 : sum 44 175=298510752669534 := sum_step h150 (by decide +kernel : part 44 150 25=14707661303841)
  have h200 : sum 44 200=307325476955271 := sum_step h175 (by decide +kernel : part 44 175 25=8814724285737)
  have h225 : sum 44 225=312031172571007 := sum_step h200 (by decide +kernel : part 44 200 25=4705695615736)
  have h250 : sum 44 250=314171098265799 := sum_step h225 (by decide +kernel : part 44 225 25=2139925694792)
  have h275 : sum 44 275=314930243228375 := sum_step h250 (by decide +kernel : part 44 250 25=759144962576)
  have h300 : sum 44 300=315099418178703 := sum_step h275 (by decide +kernel : part 44 275 25=169174950328)
  have h325 : sum 44 325=315112379472747 := sum_step h300 (by decide +kernel : part 44 300 25=12961294044)
  have h350 : sum 44 350=315142573290074 := sum_step h325 (by decide +kernel : part 44 325 25=30193817327)
  have h375 : sum 44 375=315181276489604 := sum_step h350 (by decide +kernel : part 44 350 25=38703199530)
  have h400 : sum 44 400=315192252559513 := sum_step h375 (by decide +kernel : part 44 375 25=10976069909)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row45 : strongRow 45=true := by
  have h0 : sum 45 0=0 := rfl
  have h25 : sum 45 25=71728898648907 := sum_step h0 (by decide +kernel : part 45 0 25=71728898648907)
  have h50 : sum 45 50=135169112552258 := sum_step h25 (by decide +kernel : part 45 25 25=63440213903351)
  have h75 : sum 45 75=188437536040024 := sum_step h50 (by decide +kernel : part 45 50 25=53268423487766)
  have h100 : sum 45 100=230833540279019 := sum_step h75 (by decide +kernel : part 45 75 25=42396004238995)
  have h125 : sum 45 125=262686584077766 := sum_step h100 (by decide +kernel : part 45 100 25=31853043798747)
  have h150 : sum 45 150=285125694921294 := sum_step h125 (by decide +kernel : part 45 125 25=22439110843528)
  have h175 : sum 45 175=299802037770777 := sum_step h150 (by decide +kernel : part 45 150 25=14676342849483)
  have h200 : sum 45 200=308560372223601 := sum_step h175 (by decide +kernel : part 45 175 25=8758334452824)
  have h225 : sum 45 225=313208781470842 := sum_step h200 (by decide +kernel : part 45 200 25=4648409247241)
  have h250 : sum 45 250=315304368986058 := sum_step h225 (by decide +kernel : part 45 225 25=2095587515216)
  have h275 : sum 45 275=316035912568493 := sum_step h250 (by decide +kernel : part 45 250 25=731543582435)
  have h300 : sum 45 300=316193056492074 := sum_step h275 (by decide +kernel : part 45 275 25=157143923581)
  have h325 : sum 45 325=316204999248715 := sum_step h300 (by decide +kernel : part 45 300 25=11942756641)
  have h350 : sum 45 350=316238780867599 := sum_step h325 (by decide +kernel : part 45 325 25=33781618884)
  have h375 : sum 45 375=316280037240353 := sum_step h350 (by decide +kernel : part 45 350 25=41256372754)
  have h400 : sum 45 400=316291513977999 := sum_step h375 (by decide +kernel : part 45 375 25=11476737646)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row46 : strongRow 46=true := by
  have h0 : sum 46 0=0 := rfl
  have h25 : sum 46 25=72147390582388 := sum_step h0 (by decide +kernel : part 46 0 25=72147390582388)
  have h50 : sum 46 50=135946206822638 := sum_step h25 (by decide +kernel : part 46 25 25=63798816240250)
  have h75 : sum 46 75=189483445876765 := sum_step h50 (by decide +kernel : part 46 50 25=53537239054127)
  have h100 : sum 46 100=232048508412744 := sum_step h75 (by decide +kernel : part 46 75 25=42565062535979)
  have h125 : sum 46 125=263978613385293 := sum_step h100 (by decide +kernel : part 46 100 25=31930104972549)
  have h150 : sum 46 150=286429533538030 := sum_step h125 (by decide +kernel : part 46 125 25=22450920152737)
  have h175 : sum 46 175=301064606080761 := sum_step h150 (by decide +kernel : part 46 150 25=14635072542731)
  have h200 : sum 46 200=309764029254332 := sum_step h175 (by decide +kernel : part 46 175 25=8699423173571)
  have h225 : sum 46 225=314354538069659 := sum_step h200 (by decide +kernel : part 46 200 25=4590508815327)
  have h250 : sum 46 250=316403899907768 := sum_step h225 (by decide +kernel : part 46 225 25=2049361838109)
  have h275 : sum 46 275=317107368336414 := sum_step h250 (by decide +kernel : part 46 250 25=703468428646)
  have h300 : sum 46 300=317252853928568 := sum_step h275 (by decide +kernel : part 46 275 25=145485592154)
  have h325 : sum 46 325=317264274788567 := sum_step h300 (by decide +kernel : part 46 300 25=11420859999)
  have h350 : sum 46 350=317301927751824 := sum_step h325 (by decide +kernel : part 46 325 25=37652963257)
  have h375 : sum 46 375=317345802371957 := sum_step h350 (by decide +kernel : part 46 350 25=43874620133)
  have h400 : sum 46 400=317357799373452 := sum_step h375 (by decide +kernel : part 46 375 25=11997001495)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row47 : strongRow 47=true := by
  have h0 : sum 47 0=0 := rfl
  have h25 : sum 47 25=72564756676257 := sum_step h0 (by decide +kernel : part 47 0 25=72564756676257)
  have h50 : sum 47 50=136721624224254 := sum_step h25 (by decide +kernel : part 47 25 25=64156867547997)
  have h75 : sum 47 75=190530978595967 := sum_step h50 (by decide +kernel : part 47 50 25=53809354371713)
  have h100 : sum 47 100=233260545328679 := sum_step h75 (by decide +kernel : part 47 75 25=42729566732712)
  have h125 : sum 47 125=265270411080987 := sum_step h100 (by decide +kernel : part 47 100 25=32009865752308)
  have h150 : sum 47 150=287724870932354 := sum_step h125 (by decide +kernel : part 47 125 25=22454459851367)
  have h175 : sum 47 175=302317926231088 := sum_step h150 (by decide +kernel : part 47 150 25=14593055298734)
  have h200 : sum 47 200=310959477743306 := sum_step h175 (by decide +kernel : part 47 175 25=8641551512218)
  have h225 : sum 47 225=315489040065114 := sum_step h200 (by decide +kernel : part 47 200 25=4529562321808)
  have h250 : sum 47 250=317492640020144 := sum_step h225 (by decide +kernel : part 47 225 25=2003599955030)
  have h275 : sum 47 275=318168720610666 := sum_step h250 (by decide +kernel : part 47 250 25=676080590522)
  have h300 : sum 47 300=318302783586833 := sum_step h275 (by decide +kernel : part 47 275 25=134062976167)
  have h325 : sum 47 325=318314136715466 := sum_step h300 (by decide +kernel : part 47 300 25=11353128633)
  have h350 : sum 47 350=318355914437932 := sum_step h325 (by decide +kernel : part 47 325 25=41777722466)
  have h375 : sum 47 375=318402483989382 := sum_step h350 (by decide +kernel : part 47 350 25=46569551450)
  have h400 : sum 47 400=318414998883813 := sum_step h375 (by decide +kernel : part 47 375 25=12514894431)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows42 : rows 42 6=true := by
  change ((((((true && strongRow 42) && strongRow 43) && strongRow 44) && strongRow 45) && strongRow 46) && strongRow 47) = true
  simp only [row42,row43,row44,row45,row46,row47,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
