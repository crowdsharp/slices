import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row162 : strongRow 162=true := by
  have h0 : sum 162 0=0 := rfl
  have h25 : sum 162 25=128407316477347 := sum_step h0 (by decide +kernel : part 162 0 25=128407316477347)
  have h50 : sum 162 50=237753264976850 := sum_step h25 (by decide +kernel : part 162 25 25=109345948499503)
  have h75 : sum 162 75=321000927048658 := sum_step h50 (by decide +kernel : part 162 50 25=83247662071808)
  have h100 : sum 162 100=377044079487911 := sum_step h75 (by decide +kernel : part 162 75 25=56043152439253)
  have h125 : sum 162 125=409596305262368 := sum_step h100 (by decide +kernel : part 162 100 25=32552225774457)
  have h150 : sum 162 150=425108415017475 := sum_step h125 (by decide +kernel : part 162 125 25=15512109755107)
  have h175 : sum 162 175=430506423516582 := sum_step h150 (by decide +kernel : part 162 150 25=5398008499107)
  have h200 : sum 162 200=431469283231956 := sum_step h175 (by decide +kernel : part 162 175 25=962859715374)
  have h225 : sum 162 225=431691197673674 := sum_step h200 (by decide +kernel : part 162 200 25=221914441718)
  have h250 : sum 162 250=432840554528420 := sum_step h225 (by decide +kernel : part 162 225 25=1149356854746)
  have h275 : sum 162 275=434768681914485 := sum_step h250 (by decide +kernel : part 162 250 25=1928127386065)
  have h300 : sum 162 300=436755236406896 := sum_step h275 (by decide +kernel : part 162 275 25=1986554492411)
  have h325 : sum 162 325=438206237981341 := sum_step h300 (by decide +kernel : part 162 300 25=1451001574445)
  have h350 : sum 162 350=438951719790270 := sum_step h325 (by decide +kernel : part 162 325 25=745481808929)
  have h375 : sum 162 375=439184375760693 := sum_step h350 (by decide +kernel : part 162 350 25=232655970423)
  have h400 : sum 162 400=439209261309093 := sum_step h375 (by decide +kernel : part 162 375 25=24885548400)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row163 : strongRow 163=true := by
  have h0 : sum 163 0=0 := rfl
  have h25 : sum 163 25=128958479383370 := sum_step h0 (by decide +kernel : part 163 0 25=128958479383370)
  have h50 : sum 163 50=238723419996747 := sum_step h25 (by decide +kernel : part 163 25 25=109764940613377)
  have h75 : sum 163 75=322213989995430 := sum_step h50 (by decide +kernel : part 163 50 25=83490569998683)
  have h100 : sum 163 100=378302544210640 := sum_step h75 (by decide +kernel : part 163 75 25=56088554215210)
  have h125 : sum 163 125=410787887162096 := sum_step h100 (by decide +kernel : part 163 100 25=32485342951456)
  have h150 : sum 163 150=426195673621345 := sum_step h125 (by decide +kernel : part 163 125 25=15407786459249)
  have h175 : sum 163 175=431504801671613 := sum_step h150 (by decide +kernel : part 163 150 25=5309128050268)
  have h200 : sum 163 200=432427218522727 := sum_step h175 (by decide +kernel : part 163 175 25=922416851114)
  have h225 : sum 163 225=432664671938467 := sum_step h200 (by decide +kernel : part 163 200 25=237453415740)
  have h250 : sum 163 250=433855626837438 := sum_step h225 (by decide +kernel : part 163 225 25=1190954898971)
  have h275 : sum 163 275=435823541683815 := sum_step h250 (by decide +kernel : part 163 250 25=1967914846377)
  have h300 : sum 163 300=437833398091600 := sum_step h275 (by decide +kernel : part 163 275 25=2009856407785)
  have h325 : sum 163 325=439291273628734 := sum_step h300 (by decide +kernel : part 163 300 25=1457875537134)
  have h350 : sum 163 350=440034889925757 := sum_step h325 (by decide +kernel : part 163 325 25=743616297023)
  have h375 : sum 163 375=440265056526327 := sum_step h350 (by decide +kernel : part 163 350 25=230166600570)
  have h400 : sum 163 400=440289424459937 := sum_step h375 (by decide +kernel : part 163 375 25=24367933610)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row164 : strongRow 164=true := by
  have h0 : sum 164 0=0 := rfl
  have h25 : sum 164 25=129508687286301 := sum_step h0 (by decide +kernel : part 164 0 25=129508687286301)
  have h50 : sum 164 50=239691346952219 := sum_step h25 (by decide +kernel : part 164 25 25=110182659665918)
  have h75 : sum 164 75=323390174187523 := sum_step h50 (by decide +kernel : part 164 50 25=83698827235304)
  have h100 : sum 164 100=379531342446073 := sum_step h75 (by decide +kernel : part 164 75 25=56141168258550)
  have h125 : sum 164 125=411941916542674 := sum_step h100 (by decide +kernel : part 164 100 25=32410574096601)
  have h150 : sum 164 150=427230264910218 := sum_step h125 (by decide +kernel : part 164 125 25=15288348367544)
  have h175 : sum 164 175=432449442525789 := sum_step h150 (by decide +kernel : part 164 150 25=5219177615571)
  have h200 : sum 164 200=433332074260151 := sum_step h175 (by decide +kernel : part 164 175 25=882631734362)
  have h225 : sum 164 225=433587047538390 := sum_step h200 (by decide +kernel : part 164 200 25=254973278239)
  have h250 : sum 164 250=434820785343390 := sum_step h225 (by decide +kernel : part 164 225 25=1233737805000)
  have h275 : sum 164 275=436828994050308 := sum_step h250 (by decide +kernel : part 164 250 25=2008208706918)
  have h300 : sum 164 300=438862211756151 := sum_step h275 (by decide +kernel : part 164 275 25=2033217705843)
  have h325 : sum 164 325=440326755625255 := sum_step h300 (by decide +kernel : part 164 300 25=1464543869104)
  have h350 : sum 164 350=441068329811496 := sum_step h325 (by decide +kernel : part 164 325 25=741574186241)
  have h375 : sum 164 375=441295866528612 := sum_step h350 (by decide +kernel : part 164 350 25=227536717116)
  have h400 : sum 164 400=441319698619211 := sum_step h375 (by decide +kernel : part 164 375 25=23832090599)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row165 : strongRow 165=true := by
  have h0 : sum 165 0=0 := rfl
  have h25 : sum 165 25=130063723607761 := sum_step h0 (by decide +kernel : part 165 0 25=130063723607761)
  have h50 : sum 165 50=240663855114369 := sum_step h25 (by decide +kernel : part 165 25 25=110600131506608)
  have h75 : sum 165 75=324603942860667 := sum_step h50 (by decide +kernel : part 165 50 25=83940087746298)
  have h100 : sum 165 100=380796546831627 := sum_step h75 (by decide +kernel : part 165 75 25=56192603970960)
  have h125 : sum 165 125=413145545333974 := sum_step h100 (by decide +kernel : part 165 100 25=32348998502347)
  have h150 : sum 165 150=428323374211489 := sum_step h125 (by decide +kernel : part 165 125 25=15177828877515)
  have h175 : sum 165 175=433456904033658 := sum_step h150 (by decide +kernel : part 165 150 25=5133529822169)
  have h200 : sum 165 200=434301712176314 := sum_step h175 (by decide +kernel : part 165 175 25=844808142656)
  have h225 : sum 165 225=434575042133795 := sum_step h200 (by decide +kernel : part 165 200 25=273329957481)
  have h250 : sum 165 250=435850911492684 := sum_step h225 (by decide +kernel : part 165 225 25=1275869358889)
  have h275 : sum 165 275=437898916040655 := sum_step h250 (by decide +kernel : part 165 250 25=2048004547971)
  have h300 : sum 165 300=439954654163207 := sum_step h275 (by decide +kernel : part 165 275 25=2055738122552)
  have h325 : sum 165 325=441425305959378 := sum_step h300 (by decide +kernel : part 165 300 25=1470651796171)
  have h350 : sum 165 350=442164614979222 := sum_step h325 (by decide +kernel : part 165 325 25=739309019844)
  have h375 : sum 165 375=442389535890293 := sum_step h350 (by decide +kernel : part 165 350 25=224920911071)
  have h400 : sum 165 400=442412836494140 := sum_step h375 (by decide +kernel : part 165 375 25=23300603847)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row166 : strongRow 166=true := by
  have h0 : sum 166 0=0 := rfl
  have h25 : sum 166 25=130622190560936 := sum_step h0 (by decide +kernel : part 166 0 25=130622190560936)
  have h50 : sum 166 50=241650309065338 := sum_step h25 (by decide +kernel : part 166 25 25=111028118504402)
  have h75 : sum 166 75=325814282891974 := sum_step h50 (by decide +kernel : part 166 50 25=84163973826636)
  have h100 : sum 166 100=382065846193855 := sum_step h75 (by decide +kernel : part 166 75 25=56251563301881)
  have h125 : sum 166 125=414338492617840 := sum_step h100 (by decide +kernel : part 166 100 25=32272646423985)
  have h150 : sum 166 150=429417293062459 := sum_step h125 (by decide +kernel : part 166 125 25=15078800444619)
  have h175 : sum 166 175=434463667967564 := sum_step h150 (by decide +kernel : part 166 150 25=5046374905105)
  have h200 : sum 166 200=435271177643202 := sum_step h175 (by decide +kernel : part 166 175 25=807509675638)
  have h225 : sum 166 225=435563002503789 := sum_step h200 (by decide +kernel : part 166 200 25=291824860587)
  have h250 : sum 166 250=436882827572416 := sum_step h225 (by decide +kernel : part 166 225 25=1319825068627)
  have h275 : sum 166 275=438970037098758 := sum_step h250 (by decide +kernel : part 166 250 25=2087209526342)
  have h300 : sum 166 300=441048180265818 := sum_step h275 (by decide +kernel : part 166 275 25=2078143167060)
  have h325 : sum 166 325=442524617224368 := sum_step h300 (by decide +kernel : part 166 300 25=1476436958550)
  have h350 : sum 166 350=443261469299157 := sum_step h325 (by decide +kernel : part 166 325 25=736852074789)
  have h375 : sum 166 375=443483687197511 := sum_step h350 (by decide +kernel : part 166 350 25=222217898354)
  have h400 : sum 166 400=443506465613502 := sum_step h375 (by decide +kernel : part 166 375 25=22778415991)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row167 : strongRow 167=true := by
  have h0 : sum 167 0=0 := rfl
  have h25 : sum 167 25=131167991379165 := sum_step h0 (by decide +kernel : part 167 0 25=131167991379165)
  have h50 : sum 167 50=242619957777483 := sum_step h25 (by decide +kernel : part 167 25 25=111451966398318)
  have h75 : sum 167 75=327042613848780 := sum_step h50 (by decide +kernel : part 167 50 25=84422656071297)
  have h100 : sum 167 100=383317308170885 := sum_step h75 (by decide +kernel : part 167 75 25=56274694322105)
  have h125 : sum 167 125=415525602445415 := sum_step h100 (by decide +kernel : part 167 100 25=32208294274530)
  have h150 : sum 167 150=430496293820543 := sum_step h125 (by decide +kernel : part 167 125 25=14970691375128)
  have h175 : sum 167 175=435457256182929 := sum_step h150 (by decide +kernel : part 167 150 25=4960962362386)
  have h200 : sum 167 200=436226939960043 := sum_step h175 (by decide +kernel : part 167 175 25=769683777114)
  have h225 : sum 167 225=436539742979233 := sum_step h200 (by decide +kernel : part 167 200 25=312803019190)
  have h250 : sum 167 250=437902771485202 := sum_step h225 (by decide +kernel : part 167 225 25=1363028505969)
  have h275 : sum 167 275=440030444256347 := sum_step h250 (by decide +kernel : part 167 250 25=2127672771145)
  have h300 : sum 167 300=442130517808789 := sum_step h275 (by decide +kernel : part 167 275 25=2100073552442)
  have h325 : sum 167 325=443612198320600 := sum_step h300 (by decide +kernel : part 167 300 25=1481680511811)
  have h350 : sum 167 350=444346291943930 := sum_step h325 (by decide +kernel : part 167 325 25=734093623330)
  have h375 : sum 167 375=444565764203662 := sum_step h350 (by decide +kernel : part 167 350 25=219472259732)
  have h400 : sum 167 400=444588020353930 := sum_step h375 (by decide +kernel : part 167 375 25=22256150268)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows162 : rows 162 6=true := by
  change ((((((true && strongRow 162) && strongRow 163) && strongRow 164) && strongRow 165) && strongRow 166) && strongRow 167) = true
  simp only [row162,row163,row164,row165,row166,row167,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
