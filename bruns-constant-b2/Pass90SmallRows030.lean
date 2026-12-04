import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row30 : strongRow 30=true := by
  have h0 : sum 30 0=0 := rfl
  have h25 : sum 30 25=65602763231135 := sum_step h0 (by decide +kernel : part 30 0 25=65602763231135)
  have h50 : sum 30 50=123774591512565 := sum_step h25 (by decide +kernel : part 30 25 25=58171828281430)
  have h75 : sum 30 75=173039076871633 := sum_step h50 (by decide +kernel : part 30 50 25=49264485359068)
  have h100 : sum 30 100=212835764784425 := sum_step h75 (by decide +kernel : part 30 75 25=39796687912792)
  have h125 : sum 30 125=243401240772204 := sum_step h100 (by decide +kernel : part 30 100 25=30565475987779)
  have h150 : sum 30 150=265605587273249 := sum_step h125 (by decide +kernel : part 30 125 25=22204346501045)
  have h175 : sum 30 175=280743560846898 := sum_step h150 (by decide +kernel : part 30 150 25=15137973573649)
  have h200 : sum 30 200=290310382217977 := sum_step h175 (by decide +kernel : part 30 175 25=9566821371079)
  have h225 : sum 30 225=295813851357179 := sum_step h200 (by decide +kernel : part 30 200 25=5503469139202)
  have h250 : sum 30 250=298613046435953 := sum_step h225 (by decide +kernel : part 30 225 25=2799195078774)
  have h275 : sum 30 275=299808403497190 := sum_step h250 (by decide +kernel : part 30 250 25=1195357061237)
  have h300 : sum 30 300=300196001604473 := sum_step h275 (by decide +kernel : part 30 275 25=387598107283)
  have h325 : sum 30 325=300269918942268 := sum_step h300 (by decide +kernel : part 30 300 25=73917337795)
  have h350 : sum 30 350=300274826735882 := sum_step h325 (by decide +kernel : part 30 325 25=4907793614)
  have h375 : sum 30 375=300285652558424 := sum_step h350 (by decide +kernel : part 30 350 25=10825822542)
  have h400 : sum 30 400=300290422715273 := sum_step h375 (by decide +kernel : part 30 375 25=4770156849)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row31 : strongRow 31=true := by
  have h0 : sum 31 0=0 := rfl
  have h25 : sum 31 25=66003424478603 := sum_step h0 (by decide +kernel : part 31 0 25=66003424478603)
  have h50 : sum 31 50=124524177332056 := sum_step h25 (by decide +kernel : part 31 25 25=58520752853453)
  have h75 : sum 31 75=174061629923183 := sum_step h50 (by decide +kernel : part 31 50 25=49537452591127)
  have h100 : sum 31 100=214035989828880 := sum_step h75 (by decide +kernel : part 31 75 25=39974359905697)
  have h125 : sum 31 125=244697814776136 := sum_step h100 (by decide +kernel : part 31 100 25=30661824947256)
  have h150 : sum 31 150=266935323763158 := sum_step h125 (by decide +kernel : part 31 125 25=22237508987022)
  have h175 : sum 31 175=282051996412653 := sum_step h150 (by decide +kernel : part 31 150 25=15116672649495)
  have h200 : sum 31 200=291573504585154 := sum_step h175 (by decide +kernel : part 31 175 25=9521508172501)
  have h225 : sum 31 225=297025699468703 := sum_step h200 (by decide +kernel : part 31 200 25=5452194883549)
  have h250 : sum 31 250=299778687775226 := sum_step h225 (by decide +kernel : part 31 225 25=2752988306523)
  have h275 : sum 31 275=300941349780713 := sum_step h250 (by decide +kernel : part 31 250 25=1162662005487)
  have h300 : sum 31 300=301311127326678 := sum_step h275 (by decide +kernel : part 31 275 25=369777545965)
  have h325 : sum 31 325=301378425319949 := sum_step h300 (by decide +kernel : part 31 300 25=67297993271)
  have h350 : sum 31 350=301383225620417 := sum_step h325 (by decide +kernel : part 31 325 25=4800300468)
  have h375 : sum 31 375=301395473057619 := sum_step h350 (by decide +kernel : part 31 350 25=12247437202)
  have h400 : sum 31 400=301400608893294 := sum_step h375 (by decide +kernel : part 31 375 25=5135835675)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row32 : strongRow 32=true := by
  have h0 : sum 32 0=0 := rfl
  have h25 : sum 32 25=66405296963489 := sum_step h0 (by decide +kernel : part 32 0 25=66405296963489)
  have h50 : sum 32 50=125272156596243 := sum_step h25 (by decide +kernel : part 32 25 25=58866859632754)
  have h75 : sum 32 75=175071270979464 := sum_step h50 (by decide +kernel : part 32 50 25=49799114383221)
  have h100 : sum 32 100=215222747610118 := sum_step h75 (by decide +kernel : part 32 75 25=40151476630654)
  have h125 : sum 32 125=245976492072680 := sum_step h100 (by decide +kernel : part 32 100 25=30753744462562)
  have h150 : sum 32 150=268233366588819 := sum_step h125 (by decide +kernel : part 32 125 25=22256874516139)
  have h175 : sum 32 175=283324778651819 := sum_step h150 (by decide +kernel : part 32 150 25=15091412063000)
  have h200 : sum 32 200=292796173548168 := sum_step h175 (by decide +kernel : part 32 175 25=9471394896349)
  have h225 : sum 32 225=298192538013869 := sum_step h200 (by decide +kernel : part 32 200 25=5396364465701)
  have h250 : sum 32 250=300898284131339 := sum_step h225 (by decide +kernel : part 32 225 25=2705746117470)
  have h275 : sum 32 275=302028029245338 := sum_step h250 (by decide +kernel : part 32 250 25=1129745113999)
  have h300 : sum 32 300=302379661218668 := sum_step h275 (by decide +kernel : part 32 275 25=351631973330)
  have h325 : sum 32 325=302440485039589 := sum_step h300 (by decide +kernel : part 32 300 25=60823820921)
  have h350 : sum 32 350=302445486852582 := sum_step h325 (by decide +kernel : part 32 325 25=5001812993)
  have h375 : sum 32 375=302459271753368 := sum_step h350 (by decide +kernel : part 32 350 25=13784900786)
  have h400 : sum 32 400=302464796275358 := sum_step h375 (by decide +kernel : part 32 375 25=5524521990)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row33 : strongRow 33=true := by
  have h0 : sum 33 0=0 := rfl
  have h25 : sum 33 25=66810095364373 := sum_step h0 (by decide +kernel : part 33 0 25=66810095364373)
  have h50 : sum 33 50=126025226194475 := sum_step h25 (by decide +kernel : part 33 25 25=59215130830102)
  have h75 : sum 33 75=176085622743306 := sum_step h50 (by decide +kernel : part 33 50 25=50060396548831)
  have h100 : sum 33 100=216420655232142 := sum_step h75 (by decide +kernel : part 33 75 25=40335032488836)
  have h125 : sum 33 125=247268822908521 := sum_step h100 (by decide +kernel : part 33 100 25=30848167676379)
  have h150 : sum 33 150=269544002549444 := sum_step h125 (by decide +kernel : part 33 125 25=22275179640923)
  have h175 : sum 33 175=284611397033891 := sum_step h150 (by decide +kernel : part 33 150 25=15067394484447)
  have h200 : sum 33 200=294038042368216 := sum_step h175 (by decide +kernel : part 33 175 25=9426645334325)
  have h225 : sum 33 225=299378036504080 := sum_step h200 (by decide +kernel : part 33 200 25=5339994135864)
  have h250 : sum 33 250=302035344466592 := sum_step h225 (by decide +kernel : part 33 225 25=2657307962512)
  have h275 : sum 33 275=303134124946675 := sum_step h250 (by decide +kernel : part 33 250 25=1098780480083)
  have h300 : sum 33 300=303468259813192 := sum_step h275 (by decide +kernel : part 33 275 25=334134866517)
  have h325 : sum 33 325=303522879664151 := sum_step h300 (by decide +kernel : part 33 300 25=54619850959)
  have h350 : sum 33 350=303528367571153 := sum_step h325 (by decide +kernel : part 33 325 25=5487907002)
  have h375 : sum 33 375=303543747494503 := sum_step h350 (by decide +kernel : part 33 350 25=15379923350)
  have h400 : sum 33 400=303549675526596 := sum_step h375 (by decide +kernel : part 33 375 25=5928032093)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row34 : strongRow 34=true := by
  have h0 : sum 34 0=0 := rfl
  have h25 : sum 34 25=67210872841813 := sum_step h0 (by decide +kernel : part 34 0 25=67210872841813)
  have h50 : sum 34 50=126772464856971 := sum_step h25 (by decide +kernel : part 34 25 25=59561592015158)
  have h75 : sum 34 75=177109721190171 := sum_step h50 (by decide +kernel : part 34 50 25=50337256333200)
  have h100 : sum 34 100=217610413682695 := sum_step h75 (by decide +kernel : part 34 75 25=40500692492524)
  have h125 : sum 34 125=248548504711194 := sum_step h100 (by decide +kernel : part 34 100 25=30938091028499)
  have h150 : sum 34 150=270846591315111 := sum_step h125 (by decide +kernel : part 34 125 25=22298086603917)
  have h175 : sum 34 175=285887147001406 := sum_step h150 (by decide +kernel : part 34 150 25=15040555686295)
  have h200 : sum 34 200=295261403321793 := sum_step h175 (by decide +kernel : part 34 175 25=9374256320387)
  have h225 : sum 34 225=300544269107380 := sum_step h200 (by decide +kernel : part 34 200 25=5282865785587)
  have h250 : sum 34 250=303156133385544 := sum_step h225 (by decide +kernel : part 34 225 25=2611864278164)
  have h275 : sum 34 275=304221838014208 := sum_step h250 (by decide +kernel : part 34 250 25=1065704628664)
  have h300 : sum 34 300=304538777769445 := sum_step h275 (by decide +kernel : part 34 275 25=316939755237)
  have h325 : sum 34 325=304587857493535 := sum_step h300 (by decide +kernel : part 34 300 25=49079724090)
  have h350 : sum 34 350=304594141084248 := sum_step h325 (by decide +kernel : part 34 325 25=6283590713)
  have h375 : sum 34 375=304611235502350 := sum_step h350 (by decide +kernel : part 34 350 25=17094418102)
  have h400 : sum 34 400=304617563665300 := sum_step h375 (by decide +kernel : part 34 375 25=6328162950)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row35 : strongRow 35=true := by
  have h0 : sum 35 0=0 := rfl
  have h25 : sum 35 25=67615932183375 := sum_step h0 (by decide +kernel : part 35 0 25=67615932183375)
  have h50 : sum 35 50=127526436447706 := sum_step h25 (by decide +kernel : part 35 25 25=59910504264331)
  have h75 : sum 35 75=178125288562227 := sum_step h50 (by decide +kernel : part 35 50 25=50598852114521)
  have h100 : sum 35 100=218801480199367 := sum_step h75 (by decide +kernel : part 35 75 25=40676191637140)
  have h125 : sum 35 125=249824891154602 := sum_step h100 (by decide +kernel : part 35 100 25=31023410955235)
  have h150 : sum 35 150=272142047380614 := sum_step h125 (by decide +kernel : part 35 125 25=22317156226012)
  have h175 : sum 35 175=287156279751548 := sum_step h150 (by decide +kernel : part 35 150 25=15014232370934)
  have h200 : sum 35 200=296473585313636 := sum_step h175 (by decide +kernel : part 35 175 25=9317305562088)
  have h225 : sum 35 225=301702492331561 := sum_step h200 (by decide +kernel : part 35 200 25=5228907017925)
  have h250 : sum 35 250=304265919944412 := sum_step h225 (by decide +kernel : part 35 225 25=2563427612851)
  have h275 : sum 35 275=305299233757511 := sum_step h250 (by decide +kernel : part 35 250 25=1033313813099)
  have h300 : sum 35 300=305599600345175 := sum_step h275 (by decide +kernel : part 35 275 25=300366587664)
  have h325 : sum 35 325=305643169477858 := sum_step h300 (by decide +kernel : part 35 300 25=43569132683)
  have h350 : sum 35 350=305650587954794 := sum_step h325 (by decide +kernel : part 35 325 25=7418476936)
  have h375 : sum 35 375=305669489672872 := sum_step h350 (by decide +kernel : part 35 350 25=18901718078)
  have h400 : sum 35 400=305676235822338 := sum_step h375 (by decide +kernel : part 35 375 25=6746149466)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows30 : rows 30 6=true := by
  change ((((((true && strongRow 30) && strongRow 31) && strongRow 32) && strongRow 33) && strongRow 34) && strongRow 35) = true
  simp only [row30,row31,row32,row33,row34,row35,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
