import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row36 : strongRow 36=true := by
  have h0 : sum 36 0=0 := rfl
  have h25 : sum 36 25=68021607667379 := sum_step h0 (by decide +kernel : part 36 0 25=68021607667379)
  have h50 : sum 36 50=128280952075998 := sum_step h25 (by decide +kernel : part 36 25 25=60259344408619)
  have h75 : sum 36 75=179144545329918 := sum_step h50 (by decide +kernel : part 36 50 25=50863593253920)
  have h100 : sum 36 100=219995727575527 := sum_step h75 (by decide +kernel : part 36 75 25=40851182245609)
  have h125 : sum 36 125=251103362493019 := sum_step h100 (by decide +kernel : part 36 100 25=31107634917492)
  have h150 : sum 36 150=273437979276899 := sum_step h125 (by decide +kernel : part 36 125 25=22334616783880)
  have h175 : sum 36 175=288419730375167 := sum_step h150 (by decide +kernel : part 36 150 25=14981751098268)
  have h200 : sum 36 200=297685580541216 := sum_step h175 (by decide +kernel : part 36 175 25=9265850166049)
  have h225 : sum 36 225=302856715070516 := sum_step h200 (by decide +kernel : part 36 200 25=5171134529300)
  have h250 : sum 36 250=305372870010408 := sum_step h225 (by decide +kernel : part 36 225 25=2516154939892)
  have h275 : sum 36 275=306373771735367 := sum_step h250 (by decide +kernel : part 36 250 25=1000901724959)
  have h300 : sum 36 300=306657809730044 := sum_step h275 (by decide +kernel : part 36 275 25=284037994677)
  have h325 : sum 36 325=306696284308535 := sum_step h300 (by decide +kernel : part 36 300 25=38474578491)
  have h350 : sum 36 350=306705160854401 := sum_step h325 (by decide +kernel : part 36 325 25=8876545866)
  have h375 : sum 36 375=306725938323110 := sum_step h350 (by decide +kernel : part 36 350 25=20777468709)
  have h400 : sum 36 400=306733120872350 := sum_step h375 (by decide +kernel : part 36 375 25=7182549240)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row37 : strongRow 37=true := by
  have h0 : sum 37 0=0 := rfl
  have h25 : sum 37 25=68430098049262 := sum_step h0 (by decide +kernel : part 37 0 25=68430098049262)
  have h50 : sum 37 50=129042950237222 := sum_step h25 (by decide +kernel : part 37 25 25=60612852187960)
  have h75 : sum 37 75=180174365173740 := sum_step h50 (by decide +kernel : part 37 50 25=51131414936518)
  have h100 : sum 37 100=221203567464972 := sum_step h75 (by decide +kernel : part 37 75 25=41029202291232)
  have h125 : sum 37 125=252405071782676 := sum_step h100 (by decide +kernel : part 37 100 25=31201504317704)
  have h150 : sum 37 150=274756079369845 := sum_step h125 (by decide +kernel : part 37 125 25=22351007587169)
  have h175 : sum 37 175=289712236430453 := sum_step h150 (by decide +kernel : part 37 150 25=14956157060608)
  have h200 : sum 37 200=298927921039498 := sum_step h175 (by decide +kernel : part 37 175 25=9215684609045)
  have h225 : sum 37 225=304044089051053 := sum_step h200 (by decide +kernel : part 37 200 25=5116168011555)
  have h250 : sum 37 250=306512950363600 := sum_step h225 (by decide +kernel : part 37 225 25=2468861312547)
  have h275 : sum 37 275=307483494786018 := sum_step h250 (by decide +kernel : part 37 250 25=970544422418)
  have h300 : sum 37 300=307751923758493 := sum_step h275 (by decide +kernel : part 37 275 25=268428972475)
  have h325 : sum 37 325=307785753536831 := sum_step h300 (by decide +kernel : part 37 300 25=33829778338)
  have h350 : sum 37 350=307796354287238 := sum_step h325 (by decide +kernel : part 37 325 25=10600750407)
  have h375 : sum 37 375=307819069655443 := sum_step h350 (by decide +kernel : part 37 350 25=22715368205)
  have h400 : sum 37 400=307826692333728 := sum_step h375 (by decide +kernel : part 37 375 25=7622678285)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row38 : strongRow 38=true := by
  have h0 : sum 38 0=0 := rfl
  have h25 : sum 38 25=68838478504345 := sum_step h0 (by decide +kernel : part 38 0 25=68838478504345)
  have h50 : sum 38 50=129799721100612 := sum_step h25 (by decide +kernel : part 38 25 25=60961242596267)
  have h75 : sum 38 75=181202274737576 := sum_step h50 (by decide +kernel : part 38 50 25=51402553636964)
  have h100 : sum 38 100=222401760375493 := sum_step h75 (by decide +kernel : part 38 75 25=41199485637917)
  have h125 : sum 38 125=253685387495388 := sum_step h100 (by decide +kernel : part 38 100 25=31283627119895)
  have h150 : sum 38 150=276054753506888 := sum_step h125 (by decide +kernel : part 38 125 25=22369366011500)
  have h175 : sum 38 175=290979041126193 := sum_step h150 (by decide +kernel : part 38 150 25=14924287619305)
  have h200 : sum 38 200=300139561440429 := sum_step h175 (by decide +kernel : part 38 175 25=9160520314236)
  have h225 : sum 38 225=305198734458026 := sum_step h200 (by decide +kernel : part 38 200 25=5059173017597)
  have h250 : sum 38 250=307620712141739 := sum_step h225 (by decide +kernel : part 38 225 25=2421977683713)
  have h275 : sum 38 275=308560077267180 := sum_step h250 (by decide +kernel : part 38 250 25=939365125441)
  have h300 : sum 38 300=308812856781865 := sum_step h275 (by decide +kernel : part 38 275 25=252779514685)
  have h325 : sum 38 325=308842343677705 := sum_step h300 (by decide +kernel : part 38 300 25=29486895840)
  have h350 : sum 38 350=308855068231030 := sum_step h325 (by decide +kernel : part 38 325 25=12724553325)
  have h375 : sum 38 375=308879820558466 := sum_step h350 (by decide +kernel : part 38 350 25=24752327436)
  have h400 : sum 38 400=308887889055055 := sum_step h375 (by decide +kernel : part 38 375 25=8068496589)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row39 : strongRow 39=true := by
  have h0 : sum 39 0=0 := rfl
  have h25 : sum 39 25=69247624105985 := sum_step h0 (by decide +kernel : part 39 0 25=69247624105985)
  have h50 : sum 39 50=130561964920151 := sum_step h25 (by decide +kernel : part 39 25 25=61314340814166)
  have h75 : sum 39 75=182232760087012 := sum_step h50 (by decide +kernel : part 39 50 25=51670795166861)
  have h100 : sum 39 100=223601827654203 := sum_step h75 (by decide +kernel : part 39 75 25=41369067567191)
  have h125 : sum 39 125=254973691506842 := sum_step h100 (by decide +kernel : part 39 100 25=31371863852639)
  have h150 : sum 39 150=277359942098434 := sum_step h125 (by decide +kernel : part 39 125 25=22386250591592)
  have h175 : sum 39 175=292250784056004 := sum_step h150 (by decide +kernel : part 39 150 25=14890841957570)
  have h200 : sum 39 200=301355105912445 := sum_step h175 (by decide +kernel : part 39 175 25=9104321856441)
  have h225 : sum 39 225=306357349266662 := sum_step h200 (by decide +kernel : part 39 200 25=5002243354217)
  have h250 : sum 39 250=308733353766347 := sum_step h225 (by decide +kernel : part 39 225 25=2376004499685)
  have h275 : sum 39 275=309641381581124 := sum_step h250 (by decide +kernel : part 39 250 25=908027814777)
  have h300 : sum 39 300=309879389906215 := sum_step h275 (by decide +kernel : part 39 275 25=238008325091)
  have h325 : sum 39 325=309904997678741 := sum_step h300 (by decide +kernel : part 39 300 25=25607772526)
  have h350 : sum 39 350=309920053632375 := sum_step h325 (by decide +kernel : part 39 325 25=15055953634)
  have h375 : sum 39 375=309946929792967 := sum_step h350 (by decide +kernel : part 39 350 25=26876160592)
  have h400 : sum 39 400=309955460676970 := sum_step h375 (by decide +kernel : part 39 375 25=8530884003)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row40 : strongRow 40=true := by
  have h0 : sum 40 0=0 := rfl
  have h25 : sum 40 25=69655296009613 := sum_step h0 (by decide +kernel : part 40 0 25=69655296009613)
  have h50 : sum 40 50=131316712435795 := sum_step h25 (by decide +kernel : part 40 25 25=61661416426182)
  have h75 : sum 40 75=183243114650501 := sum_step h50 (by decide +kernel : part 40 50 25=51926402214706)
  have h100 : sum 40 100=224777556093501 := sum_step h75 (by decide +kernel : part 40 75 25=41534441443000)
  have h125 : sum 40 125=256218300852121 := sum_step h100 (by decide +kernel : part 40 100 25=31440744758620)
  have h150 : sum 40 150=278607163846690 := sum_step h125 (by decide +kernel : part 40 125 25=22388862994569)
  have h175 : sum 40 175=293458039795189 := sum_step h150 (by decide +kernel : part 40 150 25=14850875948499)
  have h200 : sum 40 200=302501161533641 := sum_step h175 (by decide +kernel : part 40 175 25=9043121738452)
  have h225 : sum 40 225=307439894966748 := sum_step h200 (by decide +kernel : part 40 200 25=4938733433107)
  have h250 : sum 40 250=309766263438522 := sum_step h225 (by decide +kernel : part 40 225 25=2326368471774)
  have h275 : sum 40 275=310642873127934 := sum_step h250 (by decide +kernel : part 40 250 25=876609689412)
  have h300 : sum 40 300=310865601334591 := sum_step h275 (by decide +kernel : part 40 275 25=222728206657)
  have h325 : sum 40 325=310887582827008 := sum_step h300 (by decide +kernel : part 40 300 25=21981492417)
  have h350 : sum 40 350=310905279449983 := sum_step h325 (by decide +kernel : part 40 325 25=17696622975)
  have h375 : sum 40 375=310934417086992 := sum_step h350 (by decide +kernel : part 40 350 25=29137637009)
  have h400 : sum 40 400=310943432485158 := sum_step h375 (by decide +kernel : part 40 375 25=9015398166)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row41 : strongRow 41=true := by
  have h0 : sum 41 0=0 := rfl
  have h25 : sum 41 25=70069834480875 := sum_step h0 (by decide +kernel : part 41 0 25=70069834480875)
  have h50 : sum 41 50=132090565974925 := sum_step h25 (by decide +kernel : part 41 25 25=62020731494050)
  have h75 : sum 41 75=184294766215943 := sum_step h50 (by decide +kernel : part 41 50 25=52204200241018)
  have h100 : sum 41 100=226012303282758 := sum_step h75 (by decide +kernel : part 41 75 25=41717537066815)
  have h125 : sum 41 125=257546468471900 := sum_step h100 (by decide +kernel : part 41 100 25=31534165189142)
  have h150 : sum 41 150=279956561574982 := sum_step h125 (by decide +kernel : part 41 125 25=22410093103082)
  have h175 : sum 41 175=294780319617096 := sum_step h150 (by decide +kernel : part 41 150 25=14823758042114)
  have h200 : sum 41 200=303774243848976 := sum_step h175 (by decide +kernel : part 41 175 25=8993924231880)
  have h225 : sum 41 225=308659337314208 := sum_step h200 (by decide +kernel : part 41 200 25=4885093465232)
  have h250 : sum 41 250=310940719026352 := sum_step h225 (by decide +kernel : part 41 225 25=2281381712144)
  have h275 : sum 41 275=311788747685402 := sum_step h250 (by decide +kernel : part 41 250 25=848028659050)
  have h300 : sum 41 300=311998063911601 := sum_step h275 (by decide +kernel : part 41 275 25=209316226199)
  have h325 : sum 41 325=312017180156907 := sum_step h300 (by decide +kernel : part 41 300 25=19116245306)
  have h350 : sum 41 350=312037602806587 := sum_step h325 (by decide +kernel : part 41 325 25=20422649680)
  have h375 : sum 41 375=312068944394625 := sum_step h350 (by decide +kernel : part 41 350 25=31341588038)
  have h400 : sum 41 400=312078416929534 := sum_step h375 (by decide +kernel : part 41 375 25=9472534909)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows36 : rows 36 6=true := by
  change ((((((true && strongRow 36) && strongRow 37) && strongRow 38) && strongRow 39) && strongRow 40) && strongRow 41) = true
  simp only [row36,row37,row38,row39,row40,row41,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
