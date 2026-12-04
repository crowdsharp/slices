import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row126 : strongRow 126=true := by
  have h0 : sum 126 0=0 := rfl
  have h25 : sum 126 25=109313949101600 := sum_step h0 (by decide +kernel : part 126 0 25=109313949101600)
  have h50 : sum 126 50=203777416949992 := sum_step h25 (by decide +kernel : part 126 25 25=94463467848392)
  have h75 : sum 126 75=278312938815675 := sum_step h50 (by decide +kernel : part 126 50 25=74535521865683)
  have h100 : sum 126 100=331673753709515 := sum_step h75 (by decide +kernel : part 126 75 25=53360814893840)
  have h125 : sum 126 125=365831953729073 := sum_step h100 (by decide +kernel : part 126 100 25=34158200019558)
  have h150 : sum 126 150=384862874760696 := sum_step h125 (by decide +kernel : part 126 125 25=19030921031623)
  have h175 : sum 126 175=393607406434346 := sum_step h150 (by decide +kernel : part 126 150 25=8744531673650)
  have h200 : sum 126 200=396546749521045 := sum_step h175 (by decide +kernel : part 126 175 25=2939343086699)
  have h225 : sum 126 225=397045553496710 := sum_step h200 (by decide +kernel : part 126 200 25=498803975665)
  have h250 : sum 126 250=397182860970845 := sum_step h225 (by decide +kernel : part 126 225 25=137307474135)
  have h275 : sum 126 275=397830639814526 := sum_step h250 (by decide +kernel : part 126 250 25=647778843681)
  have h300 : sum 126 300=398860639538578 := sum_step h275 (by decide +kernel : part 126 275 25=1029999724052)
  have h325 : sum 126 325=399863728359928 := sum_step h300 (by decide +kernel : part 126 300 25=1003088821350)
  have h350 : sum 126 350=400526858562371 := sum_step h325 (by decide +kernel : part 126 325 25=663130202443)
  have h375 : sum 126 375=400796559159722 := sum_step h350 (by decide +kernel : part 126 350 25=269700597351)
  have h400 : sum 126 400=400835130030921 := sum_step h375 (by decide +kernel : part 126 375 25=38570871199)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row127 : strongRow 127=true := by
  have h0 : sum 127 0=0 := rfl
  have h25 : sum 127 25=109821557306219 := sum_step h0 (by decide +kernel : part 127 0 25=109821557306219)
  have h50 : sum 127 50=204691514931029 := sum_step h25 (by decide +kernel : part 127 25 25=94869957624810)
  have h75 : sum 127 75=279487043116833 := sum_step h50 (by decide +kernel : part 127 50 25=74795528185804)
  have h100 : sum 127 100=332936994762388 := sum_step h75 (by decide +kernel : part 127 75 25=53449951645555)
  have h125 : sum 127 125=367078273913151 := sum_step h100 (by decide +kernel : part 127 100 25=34141279150763)
  have h150 : sum 127 150=386022595426384 := sum_step h125 (by decide +kernel : part 127 125 25=18944321513233)
  have h175 : sum 127 175=394672467750967 := sum_step h150 (by decide +kernel : part 127 150 25=8649872324583)
  have h200 : sum 127 200=397546960248549 := sum_step h175 (by decide +kernel : part 127 175 25=2874492497582)
  have h225 : sum 127 225=398017568045672 := sum_step h200 (by decide +kernel : part 127 200 25=470607797123)
  have h250 : sum 127 250=398167300781024 := sum_step h225 (by decide +kernel : part 127 225 25=149732735352)
  have h275 : sum 127 275=398843574018515 := sum_step h250 (by decide +kernel : part 127 250 25=676273237491)
  have h300 : sum 127 300=399900733476879 := sum_step h275 (by decide +kernel : part 127 275 25=1057159458364)
  have h325 : sum 127 325=400920171723502 := sum_step h300 (by decide +kernel : part 127 300 25=1019438246623)
  have h350 : sum 127 350=401589264539863 := sum_step h325 (by decide +kernel : part 127 325 25=669092816361)
  have h375 : sum 127 375=401859531210239 := sum_step h350 (by decide +kernel : part 127 350 25=270266670376)
  have h400 : sum 127 400=401897929368419 := sum_step h375 (by decide +kernel : part 127 375 25=38398158180)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row128 : strongRow 128=true := by
  have h0 : sum 128 0=0 := rfl
  have h25 : sum 128 25=110334869589190 := sum_step h0 (by decide +kernel : part 128 0 25=110334869589190)
  have h50 : sum 128 50=205611376424535 := sum_step h25 (by decide +kernel : part 128 25 25=95276506835345)
  have h75 : sum 128 75=280646574394872 := sum_step h50 (by decide +kernel : part 128 50 25=75035197970337)
  have h100 : sum 128 100=334191751363081 := sum_step h75 (by decide +kernel : part 128 75 25=53545176968209)
  have h125 : sum 128 125=368301985243923 := sum_step h100 (by decide +kernel : part 128 100 25=34110233880842)
  have h150 : sum 128 150=387159411816590 := sum_step h125 (by decide +kernel : part 128 125 25=18857426572667)
  have h175 : sum 128 175=395713760719581 := sum_step h150 (by decide +kernel : part 128 150 25=8554348902991)
  have h200 : sum 128 200=398520298396143 := sum_step h175 (by decide +kernel : part 128 175 25=2806537676562)
  have h225 : sum 128 225=398964689830330 := sum_step h200 (by decide +kernel : part 128 200 25=444391434187)
  have h250 : sum 128 250=399127993321872 := sum_step h225 (by decide +kernel : part 128 225 25=163303491542)
  have h275 : sum 128 275=399834081375975 := sum_step h250 (by decide +kernel : part 128 250 25=706088054103)
  have h300 : sum 128 300=400918476324492 := sum_step h275 (by decide +kernel : part 128 275 25=1084394948517)
  have h325 : sum 128 325=401954267143622 := sum_step h300 (by decide +kernel : part 128 300 25=1035790819130)
  have h350 : sum 128 350=402629050820097 := sum_step h325 (by decide +kernel : part 128 325 25=674783676475)
  have h375 : sum 128 375=402899815041493 := sum_step h350 (by decide +kernel : part 128 350 25=270764221396)
  have h400 : sum 128 400=402938022866796 := sum_step h375 (by decide +kernel : part 128 375 25=38207825303)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row129 : strongRow 129=true := by
  have h0 : sum 129 0=0 := rfl
  have h25 : sum 129 25=110850860810644 := sum_step h0 (by decide +kernel : part 129 0 25=110850860810644)
  have h50 : sum 129 50=206532220566894 := sum_step h25 (by decide +kernel : part 129 25 25=95681359756250)
  have h75 : sum 129 75=281826502168410 := sum_step h50 (by decide +kernel : part 129 50 25=75294281601516)
  have h100 : sum 129 100=335465554024444 := sum_step h75 (by decide +kernel : part 129 75 25=53639051856034)
  have h125 : sum 129 125=369549998282003 := sum_step h100 (by decide +kernel : part 129 100 25=34084444257559)
  have h150 : sum 129 150=388324987620438 := sum_step h125 (by decide +kernel : part 129 125 25=18774989338435)
  have h175 : sum 129 175=396784723562615 := sum_step h150 (by decide +kernel : part 129 150 25=8459735942177)
  have h200 : sum 129 200=399528273972960 := sum_step h175 (by decide +kernel : part 129 175 25=2743550410345)
  have h225 : sum 129 225=399946952212963 := sum_step h200 (by decide +kernel : part 129 200 25=418678240003)
  have h250 : sum 129 250=400125160064564 := sum_step h225 (by decide +kernel : part 129 225 25=178207851601)
  have h275 : sum 129 275=400860770050060 := sum_step h250 (by decide +kernel : part 129 250 25=735609985496)
  have h300 : sum 129 300=401972206160137 := sum_step h275 (by decide +kernel : part 129 275 25=1111436110077)
  have h325 : sum 129 325=403024023883812 := sum_step h300 (by decide +kernel : part 129 300 25=1051817723675)
  have h350 : sum 129 350=403704364539945 := sum_step h325 (by decide +kernel : part 129 325 25=680340656133)
  have h375 : sum 129 375=403975503133446 := sum_step h350 (by decide +kernel : part 129 350 25=271138593501)
  have h400 : sum 129 400=404013507092140 := sum_step h375 (by decide +kernel : part 129 375 25=38003958694)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row130 : strongRow 130=true := by
  have h0 : sum 130 0=0 := rfl
  have h25 : sum 130 25=111357897555121 := sum_step h0 (by decide +kernel : part 130 0 25=111357897555121)
  have h50 : sum 130 50=207442475924410 := sum_step h25 (by decide +kernel : part 130 25 25=96084578369289)
  have h75 : sum 130 75=282975019874298 := sum_step h50 (by decide +kernel : part 130 50 25=75532543949888)
  have h100 : sum 130 100=336699719255693 := sum_step h75 (by decide +kernel : part 130 75 25=53724699381395)
  have h125 : sum 130 125=370750285586261 := sum_step h100 (by decide +kernel : part 130 100 25=34050566330568)
  have h150 : sum 130 150=389426144935071 := sum_step h125 (by decide +kernel : part 130 125 25=18675859348810)
  have h175 : sum 130 175=397789849755451 := sum_step h150 (by decide +kernel : part 130 150 25=8363704820380)
  have h200 : sum 130 200=400463924901853 := sum_step h175 (by decide +kernel : part 130 175 25=2674075146402)
  have h225 : sum 130 225=400857025580760 := sum_step h200 (by decide +kernel : part 130 200 25=393100678907)
  have h250 : sum 130 250=401051528406931 := sum_step h225 (by decide +kernel : part 130 225 25=194502826171)
  have h275 : sum 130 275=401817995814398 := sum_step h250 (by decide +kernel : part 130 250 25=766467407467)
  have h300 : sum 130 300=402957240571152 := sum_step h275 (by decide +kernel : part 130 275 25=1139244756754)
  have h325 : sum 130 325=404025326477069 := sum_step h300 (by decide +kernel : part 130 300 25=1068085905917)
  have h350 : sum 130 350=404711080413915 := sum_step h325 (by decide +kernel : part 130 325 25=685753936846)
  have h375 : sum 130 375=404982521737043 := sum_step h350 (by decide +kernel : part 130 350 25=271441323128)
  have h400 : sum 130 400=405020306248915 := sum_step h375 (by decide +kernel : part 130 375 25=37784511872)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row131 : strongRow 131=true := by
  have h0 : sum 131 0=0 := rfl
  have h25 : sum 131 25=111880125249999 := sum_step h0 (by decide +kernel : part 131 0 25=111880125249999)
  have h50 : sum 131 50=208381947739006 := sum_step h25 (by decide +kernel : part 131 25 25=96501822489007)
  have h75 : sum 131 75=284166494969492 := sum_step h50 (by decide +kernel : part 131 50 25=75784547230486)
  have h100 : sum 131 100=337990218236772 := sum_step h75 (by decide +kernel : part 131 75 25=53823723267280)
  have h125 : sum 131 125=372019990170867 := sum_step h100 (by decide +kernel : part 131 100 25=34029771934095)
  have h150 : sum 131 150=390617469785379 := sum_step h125 (by decide +kernel : part 131 125 25=18597479614512)
  have h175 : sum 131 175=398891575971423 := sum_step h150 (by decide +kernel : part 131 150 25=8274106186044)
  have h200 : sum 131 200=401504626735698 := sum_step h175 (by decide +kernel : part 131 175 25=2613050764275)
  have h225 : sum 131 225=401873760851406 := sum_step h200 (by decide +kernel : part 131 200 25=369134115708)
  have h250 : sum 131 250=402085042883889 := sum_step h225 (by decide +kernel : part 131 225 25=211282032483)
  have h275 : sum 131 275=402881582719806 := sum_step h250 (by decide +kernel : part 131 250 25=796539835917)
  have h300 : sum 131 300=404047653788387 := sum_step h275 (by decide +kernel : part 131 275 25=1166071068581)
  have h325 : sum 131 325=405131434528636 := sum_step h300 (by decide +kernel : part 131 300 25=1083780740249)
  have h350 : sum 131 350=405822229134978 := sum_step h325 (by decide +kernel : part 131 325 25=690794606342)
  have h375 : sum 131 375=406093856427596 := sum_step h350 (by decide +kernel : part 131 350 25=271627292618)
  have h400 : sum 131 400=406131412677974 := sum_step h375 (by decide +kernel : part 131 375 25=37556250378)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows126 : rows 126 6=true := by
  change ((((((true && strongRow 126) && strongRow 127) && strongRow 128) && strongRow 129) && strongRow 130) && strongRow 131) = true
  simp only [row126,row127,row128,row129,row130,row131,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
