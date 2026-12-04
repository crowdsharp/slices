import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row6 : strongRow 6=true := by
  have h0 : sum 6 0=0 := rfl
  have h25 : sum 6 25=56356882355140 := sum_step h0 (by decide +kernel : part 6 0 25=56356882355140)
  have h50 : sum 6 50=106470190133616 := sum_step h25 (by decide +kernel : part 6 25 25=50113307778476)
  have h75 : sum 6 75=149407454109009 := sum_step h50 (by decide +kernel : part 6 50 25=42937263975393)
  have h100 : sum 6 100=184822652446893 := sum_step h75 (by decide +kernel : part 6 75 25=35415198337884)
  have h125 : sum 6 125=212869905804710 := sum_step h100 (by decide +kernel : part 6 100 25=28047253357817)
  have h150 : sum 6 150=234132008309555 := sum_step h125 (by decide +kernel : part 6 125 25=21262102504845)
  have h175 : sum 6 175=249466337367824 := sum_step h150 (by decide +kernel : part 6 150 25=15334329058269)
  have h200 : sum 6 200=259909127981077 := sum_step h175 (by decide +kernel : part 6 175 25=10442790613253)
  have h225 : sum 6 225=266552614647046 := sum_step h200 (by decide +kernel : part 6 200 25=6643486665969)
  have h250 : sum 6 250=270430513375537 := sum_step h225 (by decide +kernel : part 6 225 25=3877898728491)
  have h275 : sum 6 275=272458141786314 := sum_step h250 (by decide +kernel : part 6 250 25=2027628410777)
  have h300 : sum 6 300=273368723024310 := sum_step h275 (by decide +kernel : part 6 275 25=910581237996)
  have h325 : sum 6 325=273694507761011 := sum_step h300 (by decide +kernel : part 6 300 25=325784736701)
  have h350 : sum 6 350=273774633845842 := sum_step h325 (by decide +kernel : part 6 325 25=80126084831)
  have h375 : sum 6 375=273783816148901 := sum_step h350 (by decide +kernel : part 6 350 25=9182303059)
  have h400 : sum 6 400=273783963336199 := sum_step h375 (by decide +kernel : part 6 375 25=147187298)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row7 : strongRow 7=true := by
  have h0 : sum 7 0=0 := rfl
  have h25 : sum 7 25=56726542969356 := sum_step h0 (by decide +kernel : part 7 0 25=56726542969356)
  have h50 : sum 7 50=107166621159554 := sum_step h25 (by decide +kernel : part 7 25 25=50440078190198)
  have h75 : sum 7 75=150372411542679 := sum_step h50 (by decide +kernel : part 7 50 25=43205790383125)
  have h100 : sum 7 100=185967677173613 := sum_step h75 (by decide +kernel : part 7 75 25=35595265630934)
  have h125 : sum 7 125=214132766860176 := sum_step h100 (by decide +kernel : part 7 100 25=28165089686563)
  have h150 : sum 7 150=235449868247040 := sum_step h125 (by decide +kernel : part 7 125 25=21317101386864)
  have h175 : sum 7 175=250789585048301 := sum_step h150 (by decide +kernel : part 7 150 25=15339716801261)
  have h200 : sum 7 200=261206267977549 := sum_step h175 (by decide +kernel : part 7 175 25=10416682929248)
  have h225 : sum 7 225=267810534294933 := sum_step h200 (by decide +kernel : part 7 200 25=6604266317384)
  have h250 : sum 7 250=271648611354752 := sum_step h225 (by decide +kernel : part 7 225 25=3838077059819)
  have h275 : sum 7 275=273640607515263 := sum_step h250 (by decide +kernel : part 7 250 25=1991996160511)
  have h300 : sum 7 300=274527368591512 := sum_step h275 (by decide +kernel : part 7 275 25=886761076249)
  have h325 : sum 7 325=274840243902784 := sum_step h300 (by decide +kernel : part 7 300 25=312875311272)
  have h350 : sum 7 350=274914763674171 := sum_step h325 (by decide +kernel : part 7 325 25=74519771387)
  have h375 : sum 7 375=274922764491398 := sum_step h350 (by decide +kernel : part 7 350 25=8000817227)
  have h400 : sum 7 400=274922891361391 := sum_step h375 (by decide +kernel : part 7 375 25=126869993)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row8 : strongRow 8=true := by
  have h0 : sum 8 0=0 := rfl
  have h25 : sum 8 25=57100236841936 := sum_step h0 (by decide +kernel : part 8 0 25=57100236841936)
  have h50 : sum 8 50=107866601368515 := sum_step h25 (by decide +kernel : part 8 25 25=50766364526579)
  have h75 : sum 8 75=151327975355474 := sum_step h50 (by decide +kernel : part 8 50 25=43461373986959)
  have h100 : sum 8 100=187115776996183 := sum_step h75 (by decide +kernel : part 8 75 25=35787801640709)
  have h125 : sum 8 125=215392695925393 := sum_step h100 (by decide +kernel : part 8 100 25=28276918929210)
  have h150 : sum 8 150=236756495647507 := sum_step h125 (by decide +kernel : part 8 125 25=21363799722114)
  have h175 : sum 8 175=252101945864582 := sum_step h150 (by decide +kernel : part 8 150 25=15345450217075)
  have h200 : sum 8 200=262495312523061 := sum_step h175 (by decide +kernel : part 8 175 25=10393366658479)
  have h225 : sum 8 225=269055409187448 := sum_step h200 (by decide +kernel : part 8 200 25=6560096664387)
  have h250 : sum 8 250=272850434913539 := sum_step h225 (by decide +kernel : part 8 225 25=3795025726091)
  have h275 : sum 8 275=274808773434555 := sum_step h250 (by decide +kernel : part 8 250 25=1958338521016)
  have h300 : sum 8 300=275671093467470 := sum_step h275 (by decide +kernel : part 8 275 25=862320032915)
  have h325 : sum 8 325=275970296135884 := sum_step h300 (by decide +kernel : part 8 300 25=299202668414)
  have h350 : sum 8 350=276039708237564 := sum_step h325 (by decide +kernel : part 8 325 25=69412101680)
  have h375 : sum 8 375=276046619368272 := sum_step h350 (by decide +kernel : part 8 350 25=6911130708)
  have h400 : sum 8 400=276046750973559 := sum_step h375 (by decide +kernel : part 8 375 25=131605287)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row9 : strongRow 9=true := by
  have h0 : sum 9 0=0 := rfl
  have h25 : sum 9 25=57475636000201 := sum_step h0 (by decide +kernel : part 9 0 25=57475636000201)
  have h50 : sum 9 50=108571305440367 := sum_step h25 (by decide +kernel : part 9 25 25=51095669440166)
  have h75 : sum 9 75=152293010128093 := sum_step h50 (by decide +kernel : part 9 50 25=43721704687726)
  have h100 : sum 9 100=188267870047426 := sum_step h75 (by decide +kernel : part 9 75 25=35974859919333)
  have h125 : sum 9 125=216663640912436 := sum_step h100 (by decide +kernel : part 9 100 25=28395770865010)
  have h150 : sum 9 150=238077716699230 := sum_step h125 (by decide +kernel : part 9 125 25=21414075786794)
  have h175 : sum 9 175=253425661995780 := sum_step h150 (by decide +kernel : part 9 150 25=15347945296550)
  have h200 : sum 9 200=263793153478598 := sum_step h175 (by decide +kernel : part 9 175 25=10367491482818)
  have h225 : sum 9 225=270314090215844 := sum_step h200 (by decide +kernel : part 9 200 25=6520936737246)
  have h250 : sum 9 250=274066819838125 := sum_step h225 (by decide +kernel : part 9 225 25=3752729622281)
  have h275 : sum 9 275=275990752671017 := sum_step h250 (by decide +kernel : part 9 250 25=1923932832892)
  have h300 : sum 9 300=276829226349621 := sum_step h275 (by decide +kernel : part 9 275 25=838473678604)
  have h325 : sum 9 325=277115618739028 := sum_step h300 (by decide +kernel : part 9 300 25=286392389407)
  have h350 : sum 9 350=277180054017629 := sum_step h325 (by decide +kernel : part 9 325 25=64435278601)
  have h375 : sum 9 375=277185954397250 := sum_step h350 (by decide +kernel : part 9 350 25=5900379621)
  have h400 : sum 9 400=277186115508618 := sum_step h375 (by decide +kernel : part 9 375 25=161111368)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row10 : strongRow 10=true := by
  have h0 : sum 10 0=0 := rfl
  have h25 : sum 10 25=57849167865731 := sum_step h0 (by decide +kernel : part 10 0 25=57849167865731)
  have h50 : sum 10 50=109271254132006 := sum_step h25 (by decide +kernel : part 10 25 25=51422086266275)
  have h75 : sum 10 75=153253378438969 := sum_step h50 (by decide +kernel : part 10 50 25=43982124306963)
  have h100 : sum 10 100=189409673646149 := sum_step h75 (by decide +kernel : part 10 75 25=36156295207180)
  have h125 : sum 10 125=217912837838763 := sum_step h100 (by decide +kernel : part 10 100 25=28503164192614)
  have h150 : sum 10 150=239376099982362 := sum_step h125 (by decide +kernel : part 10 125 25=21463262143599)
  have h175 : sum 10 175=254723109303134 := sum_step h150 (by decide +kernel : part 10 150 25=15347009320772)
  have h200 : sum 10 200=265059567671558 := sum_step h175 (by decide +kernel : part 10 175 25=10336458368424)
  have h225 : sum 10 225=271536077632282 := sum_step h200 (by decide +kernel : part 10 200 25=6476509960724)
  have h250 : sum 10 250=275245267688125 := sum_step h225 (by decide +kernel : part 10 225 25=3709190055843)
  have h275 : sum 10 275=277132855818225 := sum_step h250 (by decide +kernel : part 10 250 25=1887588130100)
  have h300 : sum 10 300=277947187983323 := sum_step h275 (by decide +kernel : part 10 275 25=814332165098)
  have h325 : sum 10 325=278220746213948 := sum_step h300 (by decide +kernel : part 10 300 25=273558230625)
  have h350 : sum 10 350=278280203822535 := sum_step h325 (by decide +kernel : part 10 325 25=59457608587)
  have h375 : sum 10 375=278285151688180 := sum_step h350 (by decide +kernel : part 10 350 25=4947865645)
  have h400 : sum 10 400=278285370008230 := sum_step h375 (by decide +kernel : part 10 375 25=218320050)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row11 : strongRow 11=true := by
  have h0 : sum 11 0=0 := rfl
  have h25 : sum 11 25=58226851855109 := sum_step h0 (by decide +kernel : part 11 0 25=58226851855109)
  have h50 : sum 11 50=109981492359724 := sum_step h25 (by decide +kernel : part 11 25 25=51754640504615)
  have h75 : sum 11 75=154228906856729 := sum_step h50 (by decide +kernel : part 11 50 25=44247414497005)
  have h100 : sum 11 100=190574238973522 := sum_step h75 (by decide +kernel : part 11 75 25=36345332116793)
  have h125 : sum 11 125=219191966211599 := sum_step h100 (by decide +kernel : part 11 100 25=28617727238077)
  have h150 : sum 11 150=240708417931585 := sum_step h125 (by decide +kernel : part 11 125 25=21516451719986)
  have h175 : sum 11 175=256057837427409 := sum_step h150 (by decide +kernel : part 11 150 25=15349419495824)
  have h200 : sum 11 200=266368131291864 := sum_step h175 (by decide +kernel : part 11 175 25=10310293864455)
  have h225 : sum 11 225=272805328956017 := sum_step h200 (by decide +kernel : part 11 200 25=6437197664153)
  have h250 : sum 11 250=276472511341491 := sum_step h225 (by decide +kernel : part 11 225 25=3667182385474)
  have h275 : sum 11 275=278325636203858 := sum_step h250 (by decide +kernel : part 11 250 25=1853124862367)
  have h300 : sum 11 300=279117341726792 := sum_step h275 (by decide +kernel : part 11 275 25=791705522934)
  have h325 : sum 11 325=279378431317607 := sum_step h300 (by decide +kernel : part 11 300 25=261089590815)
  have h350 : sum 11 350=279433277622727 := sum_step h325 (by decide +kernel : part 11 325 25=54846305120)
  have h375 : sum 11 375=279437406286220 := sum_step h350 (by decide +kernel : part 11 350 25=4128663493)
  have h400 : sum 11 400=279437707230748 := sum_step h375 (by decide +kernel : part 11 375 25=300944528)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows6 : rows 6 6=true := by
  change ((((((true && strongRow 6) && strongRow 7) && strongRow 8) && strongRow 9) && strongRow 10) && strongRow 11) = true
  simp only [row6,row7,row8,row9,row10,row11,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
