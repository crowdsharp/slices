import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row18 : strongRow 18=true := by
  have h0 : sum 18 0=0 := rfl
  have h25 : sum 18 25=60894995877075 := sum_step h0 (by decide +kernel : part 18 0 25=60894995877075)
  have h50 : sum 18 50=114980695727983 := sum_step h25 (by decide +kernel : part 18 25 25=54085699850908)
  have h75 : sum 18 75=161069077401665 := sum_step h50 (by decide +kernel : part 18 50 25=46088381673682)
  have h100 : sum 18 100=198702721647510 := sum_step h75 (by decide +kernel : part 18 75 25=37633644245845)
  have h125 : sum 18 125=228081683730189 := sum_step h100 (by decide +kernel : part 18 100 25=29378962082679)
  have h150 : sum 18 150=249904140102181 := sum_step h125 (by decide +kernel : part 18 125 25=21822456371992)
  have h175 : sum 18 175=265226965806916 := sum_step h150 (by decide +kernel : part 18 150 25=15322825704735)
  have h200 : sum 18 200=275303601328447 := sum_step h175 (by decide +kernel : part 18 175 25=10076635521531)
  have h225 : sum 18 225=281423097014624 := sum_step h200 (by decide +kernel : part 18 200 25=6119495686177)
  have h250 : sum 18 250=284780413342113 := sum_step h225 (by decide +kernel : part 18 225 25=3357316327489)
  have h275 : sum 18 275=286387729779080 := sum_step h250 (by decide +kernel : part 18 250 25=1607316436967)
  have h300 : sum 18 300=287019218253427 := sum_step h275 (by decide +kernel : part 18 275 25=631488474347)
  have h325 : sum 18 325=287199698028016 := sum_step h300 (by decide +kernel : part 18 300 25=180479774589)
  have h350 : sum 18 350=287227007521160 := sum_step h325 (by decide +kernel : part 18 325 25=27309493144)
  have h375 : sum 18 375=287228454611355 := sum_step h350 (by decide +kernel : part 18 350 25=1447090195)
  have h400 : sum 18 400=287229780636117 := sum_step h375 (by decide +kernel : part 18 375 25=1326024762)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row19 : strongRow 19=true := by
  have h0 : sum 19 0=0 := rfl
  have h25 : sum 19 25=61281831154527 := sum_step h0 (by decide +kernel : part 19 0 25=61281831154527)
  have h50 : sum 19 50=115704017956254 := sum_step h25 (by decide +kernel : part 19 25 25=54422186801727)
  have h75 : sum 19 75=162054411953778 := sum_step h50 (by decide +kernel : part 19 50 25=46350393997524)
  have h100 : sum 19 100=199877250071357 := sum_step h75 (by decide +kernel : part 19 75 25=37822838117579)
  have h125 : sum 19 125=229354929957467 := sum_step h100 (by decide +kernel : part 19 100 25=29477679886110)
  have h150 : sum 19 150=251219015219327 := sum_step h125 (by decide +kernel : part 19 125 25=21864085261860)
  have h175 : sum 19 175=266534338857548 := sum_step h150 (by decide +kernel : part 19 150 25=15315323638221)
  have h200 : sum 19 200=276571060232433 := sum_step h175 (by decide +kernel : part 19 175 25=10036721374885)
  have h225 : sum 19 225=282646185914652 := sum_step h200 (by decide +kernel : part 19 200 25=6075125682219)
  have h250 : sum 19 250=285956863656275 := sum_step h225 (by decide +kernel : part 19 225 25=3310677741623)
  have h275 : sum 19 275=287529400732058 := sum_step h250 (by decide +kernel : part 19 250 25=1572537075783)
  have h300 : sum 19 300=288139632962526 := sum_step h275 (by decide +kernel : part 19 275 25=610232230468)
  have h325 : sum 19 325=288309201392354 := sum_step h300 (by decide +kernel : part 19 300 25=169568429828)
  have h350 : sum 19 350=288333432413687 := sum_step h325 (by decide +kernel : part 19 325 25=24231021333)
  have h375 : sum 19 375=288334980526148 := sum_step h350 (by decide +kernel : part 19 350 25=1548112461)
  have h400 : sum 19 400=288336513623647 := sum_step h375 (by decide +kernel : part 19 375 25=1533097499)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row20 : strongRow 20=true := by
  have h0 : sum 20 0=0 := rfl
  have h25 : sum 20 25=61664025191704 := sum_step h0 (by decide +kernel : part 20 0 25=61664025191704)
  have h50 : sum 20 50=116412954225601 := sum_step h25 (by decide +kernel : part 20 25 25=54748929033897)
  have h75 : sum 20 75=163013748481822 := sum_step h50 (by decide +kernel : part 20 50 25=46600794256221)
  have h100 : sum 20 100=200998823094720 := sum_step h75 (by decide +kernel : part 20 75 25=37985074612898)
  have h125 : sum 20 125=230565177978373 := sum_step h100 (by decide +kernel : part 20 100 25=29566354883653)
  have h150 : sum 20 150=252446661943911 := sum_step h125 (by decide +kernel : part 20 125 25=21881483965538)
  have h175 : sum 20 175=267736899557586 := sum_step h150 (by decide +kernel : part 20 150 25=15290237613675)
  have h200 : sum 20 200=277728166640637 := sum_step h175 (by decide +kernel : part 20 175 25=9991267083051)
  have h225 : sum 20 225=283741665643788 := sum_step h200 (by decide +kernel : part 20 200 25=6013499003151)
  have h250 : sum 20 250=287002098331311 := sum_step h225 (by decide +kernel : part 20 225 25=3260432687523)
  have h275 : sum 20 275=288535899514575 := sum_step h250 (by decide +kernel : part 20 250 25=1533801183264)
  have h300 : sum 20 300=289122385764208 := sum_step h275 (by decide +kernel : part 20 275 25=586486249633)
  have h325 : sum 20 325=289281207245835 := sum_step h300 (by decide +kernel : part 20 300 25=158821481627)
  have h350 : sum 20 350=289302267194648 := sum_step h325 (by decide +kernel : part 20 325 25=21059948813)
  have h375 : sum 20 375=289304081962846 := sum_step h350 (by decide +kernel : part 20 350 25=1814768198)
  have h400 : sum 20 400=289305849301105 := sum_step h375 (by decide +kernel : part 20 375 25=1767338259)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row21 : strongRow 21=true := by
  have h0 : sum 21 0=0 := rfl
  have h25 : sum 21 25=62055510388169 := sum_step h0 (by decide +kernel : part 21 0 25=62055510388169)
  have h50 : sum 21 50=117152999287776 := sum_step h25 (by decide +kernel : part 21 25 25=55097488899607)
  have h75 : sum 21 75=164037243741943 := sum_step h50 (by decide +kernel : part 21 50 25=46884244454167)
  have h100 : sum 21 100=202216347362632 := sum_step h75 (by decide +kernel : part 21 75 25=38179103620689)
  have h125 : sum 21 125=231909722122575 := sum_step h100 (by decide +kernel : part 21 100 25=29693374759943)
  have h150 : sum 21 150=253841250373683 := sum_step h125 (by decide +kernel : part 21 125 25=21931528251108)
  have h175 : sum 21 175=269134555392197 := sum_step h150 (by decide +kernel : part 21 150 25=15293305018514)
  have h200 : sum 21 200=279103041259369 := sum_step h175 (by decide +kernel : part 21 175 25=9968485867172)
  have h225 : sum 21 225=285073218046179 := sum_step h200 (by decide +kernel : part 21 200 25=5970176786810)
  have h250 : sum 21 250=288294060655328 := sum_step h225 (by decide +kernel : part 21 225 25=3220842609149)
  have h275 : sum 21 275=289796908013795 := sum_step h250 (by decide +kernel : part 21 250 25=1502847358467)
  have h300 : sum 21 300=290363565516980 := sum_step h275 (by decide +kernel : part 21 275 25=566657503185)
  have h325 : sum 21 325=290513426629942 := sum_step h300 (by decide +kernel : part 21 300 25=149861112962)
  have h350 : sum 21 350=290531887736494 := sum_step h325 (by decide +kernel : part 21 325 25=18461106552)
  have h375 : sum 21 375=290534070916209 := sum_step h350 (by decide +kernel : part 21 350 25=2183179715)
  have h400 : sum 21 400=290536063826293 := sum_step h375 (by decide +kernel : part 21 375 25=1992910084)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row22 : strongRow 22=true := by
  have h0 : sum 22 0=0 := rfl
  have h25 : sum 22 25=62445931032446 := sum_step h0 (by decide +kernel : part 22 0 25=62445931032446)
  have h50 : sum 22 50=117880432905096 := sum_step h25 (by decide +kernel : part 22 25 25=55434501872650)
  have h75 : sum 22 75=165027264783099 := sum_step h50 (by decide +kernel : part 22 50 25=47146831878003)
  have h100 : sum 22 100=203394460162713 := sum_step h75 (by decide +kernel : part 22 75 25=38367195379614)
  have h125 : sum 22 125=233180496762136 := sum_step h100 (by decide +kernel : part 22 100 25=29786036599423)
  have h150 : sum 22 150=255150094282354 := sum_step h125 (by decide +kernel : part 22 125 25=21969597520218)
  have h175 : sum 22 175=270432329663893 := sum_step h150 (by decide +kernel : part 22 150 25=15282235381539)
  have h200 : sum 22 200=280357998243220 := sum_step h175 (by decide +kernel : part 22 175 25=9925668579327)
  have h225 : sum 22 225=286280307283560 := sum_step h200 (by decide +kernel : part 22 200 25=5922309040340)
  have h250 : sum 22 250=289453859763494 := sum_step h225 (by decide +kernel : part 22 225 25=3173552479934)
  have h275 : sum 22 275=290922211668687 := sum_step h250 (by decide +kernel : part 22 250 25=1468351905193)
  have h300 : sum 22 300=291468008522646 := sum_step h275 (by decide +kernel : part 22 275 25=545796853959)
  have h325 : sum 22 325=291607847230398 := sum_step h300 (by decide +kernel : part 22 300 25=139838707752)
  have h350 : sum 22 350=291623844040506 := sum_step h325 (by decide +kernel : part 22 325 25=15996810108)
  have h375 : sum 22 375=291626539664404 := sum_step h350 (by decide +kernel : part 22 350 25=2695623898)
  have h400 : sum 22 400=291628783367541 := sum_step h375 (by decide +kernel : part 22 375 25=2243703137)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row23 : strongRow 23=true := by
  have h0 : sum 23 0=0 := rfl
  have h25 : sum 23 25=62837120896272 := sum_step h0 (by decide +kernel : part 23 0 25=62837120896272)
  have h50 : sum 23 50=118612171023182 := sum_step h25 (by decide +kernel : part 23 25 25=55775050126910)
  have h75 : sum 23 75=166022123201374 := sum_step h50 (by decide +kernel : part 23 50 25=47409952178192)
  have h100 : sum 23 100=204567759263487 := sum_step h75 (by decide +kernel : part 23 75 25=38545636062113)
  have h125 : sum 23 125=234460891757676 := sum_step h100 (by decide +kernel : part 23 100 25=29893132494189)
  have h150 : sum 23 150=256464134205896 := sum_step h125 (by decide +kernel : part 23 125 25=22003242448220)
  have h175 : sum 23 175=271734119706236 := sum_step h150 (by decide +kernel : part 23 150 25=15269985500340)
  have h200 : sum 23 200=281617479489275 := sum_step h175 (by decide +kernel : part 23 175 25=9883359783039)
  have h225 : sum 23 225=287489938471827 := sum_step h200 (by decide +kernel : part 23 200 25=5872458982552)
  have h250 : sum 23 250=290617219598247 := sum_step h225 (by decide +kernel : part 23 225 25=3127281126420)
  have h275 : sum 23 275=292050993983591 := sum_step h250 (by decide +kernel : part 23 250 25=1433774385344)
  have h300 : sum 23 300=292576044031013 := sum_step h275 (by decide +kernel : part 23 275 25=525050047422)
  have h325 : sum 23 325=292706655540314 := sum_step h300 (by decide +kernel : part 23 300 25=130611509301)
  have h350 : sum 23 350=292720367268992 := sum_step h325 (by decide +kernel : part 23 325 25=13711728678)
  have h375 : sum 23 375=292723722181063 := sum_step h350 (by decide +kernel : part 23 350 25=3354912071)
  have h400 : sum 23 400=292726236328996 := sum_step h375 (by decide +kernel : part 23 375 25=2514147933)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows18 : rows 18 6=true := by
  change ((((((true && strongRow 18) && strongRow 19) && strongRow 20) && strongRow 21) && strongRow 22) && strongRow 23) = true
  simp only [row18,row19,row20,row21,row22,row23,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
