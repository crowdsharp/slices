import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row78 : strongRow 78=true := by
  have h0 : sum 78 0=0 := rfl
  have h25 : sum 78 25=86128954739161 := sum_step h0 (by decide +kernel : part 78 0 25=86128954739161)
  have h50 : sum 78 50=161723473128759 := sum_step h25 (by decide +kernel : part 78 25 25=75594518389598)
  have h75 : sum 78 75=223810315984773 := sum_step h50 (by decide +kernel : part 78 50 25=62086842856014)
  have h100 : sum 78 100=271376417696941 := sum_step h75 (by decide +kernel : part 78 75 25=47566101712168)
  have h125 : sum 78 125=305159131291403 := sum_step h100 (by decide +kernel : part 78 100 25=33782713594462)
  have h150 : sum 78 150=327123454089556 := sum_step h125 (by decide +kernel : part 78 125 25=21964322798153)
  have h175 : sum 78 175=339949343622997 := sum_step h150 (by decide +kernel : part 78 150 25=12825889533441)
  have h200 : sum 78 200=346443940833145 := sum_step h175 (by decide +kernel : part 78 175 25=6494597210148)
  have h225 : sum 78 225=349107959155303 := sum_step h200 (by decide +kernel : part 78 200 25=2664018322158)
  have h250 : sum 78 250=349866200632910 := sum_step h225 (by decide +kernel : part 78 225 25=758241477607)
  have h275 : sum 78 275=349954131806181 := sum_step h250 (by decide +kernel : part 78 250 25=87931173271)
  have h300 : sum 78 300=350036523447561 := sum_step h275 (by decide +kernel : part 78 275 25=82391641380)
  have h325 : sum 78 325=350264362636183 := sum_step h300 (by decide +kernel : part 78 300 25=227839188622)
  have h350 : sum 78 350=350520084416855 := sum_step h325 (by decide +kernel : part 78 325 25=255721780672)
  have h375 : sum 78 375=350671727328149 := sum_step h350 (by decide +kernel : part 78 350 25=151642911294)
  have h400 : sum 78 400=350701164535600 := sum_step h375 (by decide +kernel : part 78 375 25=29437207451)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row79 : strongRow 79=true := by
  have h0 : sum 79 0=0 := rfl
  have h25 : sum 79 25=86585929078857 := sum_step h0 (by decide +kernel : part 79 0 25=86585929078857)
  have h50 : sum 79 50=162562409999689 := sum_step h25 (by decide +kernel : part 79 25 25=75976480920832)
  have h75 : sum 79 75=224911780664340 := sum_step h50 (by decide +kernel : part 79 50 25=62349370664651)
  have h100 : sum 79 100=272622109220025 := sum_step h75 (by decide +kernel : part 79 75 25=47710328555685)
  have h125 : sum 79 125=306442720315467 := sum_step h100 (by decide +kernel : part 79 100 25=33820611095442)
  have h150 : sum 79 150=328375362794914 := sum_step h125 (by decide +kernel : part 79 125 25=21932642479447)
  have h175 : sum 79 175=341128464178646 := sum_step h150 (by decide +kernel : part 79 150 25=12753101383732)
  have h200 : sum 79 200=347547193091581 := sum_step h175 (by decide +kernel : part 79 175 25=6418728912935)
  have h225 : sum 79 225=350155538858815 := sum_step h200 (by decide +kernel : part 79 200 25=2608345767234)
  have h250 : sum 79 250=350881640120910 := sum_step h225 (by decide +kernel : part 79 225 25=726101262095)
  have h275 : sum 79 275=350960955411866 := sum_step h250 (by decide +kernel : part 79 250 25=79315290956)
  have h300 : sum 79 300=351052596713118 := sum_step h275 (by decide +kernel : part 79 275 25=91641301252)
  have h325 : sum 79 325=351293038999546 := sum_step h300 (by decide +kernel : part 79 300 25=240442286428)
  have h350 : sum 79 350=351557589309568 := sum_step h325 (by decide +kernel : part 79 325 25=264550310022)
  have h375 : sum 79 375=351712885467137 := sum_step h350 (by decide +kernel : part 79 350 25=155296157569)
  have h400 : sum 79 400=351742817618070 := sum_step h375 (by decide +kernel : part 79 375 25=29932150933)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row80 : strongRow 80=true := by
  have h0 : sum 80 0=0 := rfl
  have h25 : sum 80 25=87038766496068 := sum_step h0 (by decide +kernel : part 80 0 25=87038766496068)
  have h50 : sum 80 50=163383678430387 := sum_step h25 (by decide +kernel : part 80 25 25=76344911934319)
  have h75 : sum 80 75=225985840673191 := sum_step h50 (by decide +kernel : part 80 50 25=62602162242804)
  have h100 : sum 80 100=273829016669390 := sum_step h75 (by decide +kernel : part 80 75 25=47843175996199)
  have h125 : sum 80 125=307665961497222 := sum_step h100 (by decide +kernel : part 80 100 25=33836944827832)
  have h150 : sum 80 150=329548509077950 := sum_step h125 (by decide +kernel : part 80 125 25=21882547580728)
  have h175 : sum 80 175=342221855810079 := sum_step h150 (by decide +kernel : part 80 150 25=12673346732129)
  have h200 : sum 80 200=348559192839703 := sum_step h175 (by decide +kernel : part 80 175 25=6337337029624)
  have h225 : sum 80 225=351105040260762 := sum_step h200 (by decide +kernel : part 80 200 25=2545847421059)
  have h250 : sum 80 250=351798145587030 := sum_step h225 (by decide +kernel : part 80 225 25=693105326268)
  have h275 : sum 80 275=351869422951190 := sum_step h250 (by decide +kernel : part 80 250 25=71277364160)
  have h300 : sum 80 300=351971219220598 := sum_step h275 (by decide +kernel : part 80 275 25=101796269408)
  have h325 : sum 80 325=352224978248737 := sum_step h300 (by decide +kernel : part 80 300 25=253759028139)
  have h350 : sum 80 350=352498830497125 := sum_step h325 (by decide +kernel : part 80 325 25=273852248388)
  have h375 : sum 80 375=352657804409198 := sum_step h350 (by decide +kernel : part 80 350 25=158973912073)
  have h400 : sum 80 400=352688219207396 := sum_step h375 (by decide +kernel : part 80 375 25=30414798198)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row81 : strongRow 81=true := by
  have h0 : sum 81 0=0 := rfl
  have h25 : sum 81 25=87501073904335 := sum_step h0 (by decide +kernel : part 81 0 25=87501073904335)
  have h50 : sum 81 50=164238940794921 := sum_step h25 (by decide +kernel : part 81 25 25=76737866890586)
  have h75 : sum 81 75=227117527765261 := sum_step h50 (by decide +kernel : part 81 50 25=62878586970340)
  have h100 : sum 81 100=275118840021457 := sum_step h75 (by decide +kernel : part 81 75 25=48001312256196)
  have h125 : sum 81 125=309006033710590 := sum_step h100 (by decide +kernel : part 81 100 25=33887193689133)
  have h150 : sum 81 150=330862885842713 := sum_step h125 (by decide +kernel : part 81 125 25=21856852132123)
  have h175 : sum 81 175=343471809337228 := sum_step h150 (by decide +kernel : part 81 150 25=12608923494515)
  have h200 : sum 81 200=349741235547538 := sum_step h175 (by decide +kernel : part 81 175 25=6269426210310)
  have h225 : sum 81 225=352233971696557 := sum_step h200 (by decide +kernel : part 81 200 25=2492736149019)
  have h250 : sum 81 250=352897400264966 := sum_step h225 (by decide +kernel : part 81 225 25=663428568409)
  have h275 : sum 81 275=352962232763145 := sum_step h250 (by decide +kernel : part 81 250 25=64832498179)
  have h300 : sum 81 300=353074094735335 := sum_step h275 (by decide +kernel : part 81 275 25=111861972190)
  have h325 : sum 81 325=353340573355656 := sum_step h300 (by decide +kernel : part 81 300 25=266478620321)
  have h350 : sum 81 350=353623190775255 := sum_step h325 (by decide +kernel : part 81 325 25=282617419599)
  have h375 : sum 81 375=353785648600272 := sum_step h350 (by decide +kernel : part 81 350 25=162457825017)
  have h400 : sum 81 400=353816521214923 := sum_step h375 (by decide +kernel : part 81 375 25=30872614651)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row82 : strongRow 82=true := by
  have h0 : sum 82 0=0 := rfl
  have h25 : sum 82 25=87959989259817 := sum_step h0 (by decide +kernel : part 82 0 25=87959989259817)
  have h50 : sum 82 50=165077450044024 := sum_step h25 (by decide +kernel : part 82 25 25=77117460784207)
  have h75 : sum 82 75=228222837595999 := sum_step h50 (by decide +kernel : part 82 50 25=63145387551975)
  have h100 : sum 82 100=276360493172230 := sum_step h75 (by decide +kernel : part 82 75 25=48137655576231)
  have h125 : sum 82 125=310281851872521 := sum_step h100 (by decide +kernel : part 82 100 25=33921358700291)
  have h150 : sum 82 150=332102867854123 := sum_step h125 (by decide +kernel : part 82 125 25=21821015981602)
  have h175 : sum 82 175=344636593999486 := sum_step h150 (by decide +kernel : part 82 150 25=12533726145363)
  have h200 : sum 82 200=350828877204996 := sum_step h175 (by decide +kernel : part 82 175 25=6192283205510)
  have h225 : sum 82 225=353263917272302 := sum_step h200 (by decide +kernel : part 82 200 25=2435040067306)
  have h250 : sum 82 250=353897880613074 := sum_step h225 (by decide +kernel : part 82 225 25=633963340772)
  have h275 : sum 82 275=353956632780589 := sum_step h250 (by decide +kernel : part 82 250 25=58752167515)
  have h300 : sum 82 300=354079504680967 := sum_step h275 (by decide +kernel : part 82 275 25=122871900378)
  have h325 : sum 82 325=354359250384654 := sum_step h300 (by decide +kernel : part 82 300 25=279745703687)
  have h350 : sum 82 350=354650984933543 := sum_step h325 (by decide +kernel : part 82 325 25=291734548889)
  have h375 : sum 82 375=354817061696661 := sum_step h350 (by decide +kernel : part 82 350 25=166076763118)
  have h400 : sum 82 400=354848397696004 := sum_step h375 (by decide +kernel : part 82 375 25=31335999343)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row83 : strongRow 83=true := by
  have h0 : sum 83 0=0 := rfl
  have h25 : sum 83 25=88420765653748 := sum_step h0 (by decide +kernel : part 83 0 25=88420765653748)
  have h50 : sum 83 50=165919477393840 := sum_step h25 (by decide +kernel : part 83 25 25=77498711740092)
  have h75 : sum 83 75=229336287592187 := sum_step h50 (by decide +kernel : part 83 50 25=63416810198347)
  have h100 : sum 83 100=277609330702633 := sum_step h75 (by decide +kernel : part 83 75 25=48273043110446)
  have h125 : sum 83 125=311563278890264 := sum_step h100 (by decide +kernel : part 83 100 25=33953948187631)
  have h150 : sum 83 150=333347778957313 := sum_step h125 (by decide +kernel : part 83 125 25=21784500067049)
  have h175 : sum 83 175=345806324054141 := sum_step h150 (by decide +kernel : part 83 150 25=12458545096828)
  have h200 : sum 83 200=351921706448574 := sum_step h175 (by decide +kernel : part 83 175 25=6115382394433)
  have h225 : sum 83 225=354302134216184 := sum_step h200 (by decide +kernel : part 83 200 25=2380427767610)
  have h250 : sum 83 250=354906830868342 := sum_step h225 (by decide +kernel : part 83 225 25=604696652158)
  have h275 : sum 83 275=354960530386763 := sum_step h250 (by decide +kernel : part 83 250 25=53699518421)
  have h300 : sum 83 300=355094757558607 := sum_step h275 (by decide +kernel : part 83 275 25=134227171844)
  have h325 : sum 83 325=355388034097764 := sum_step h300 (by decide +kernel : part 83 300 25=293276539157)
  have h350 : sum 83 350=355689083949752 := sum_step h325 (by decide +kernel : part 83 325 25=301049851988)
  have h375 : sum 83 375=355858661632960 := sum_step h350 (by decide +kernel : part 83 350 25=169577683208)
  have h400 : sum 83 400=355890443259663 := sum_step h375 (by decide +kernel : part 83 375 25=31781626703)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows78 : rows 78 6=true := by
  change ((((((true && strongRow 78) && strongRow 79) && strongRow 80) && strongRow 81) && strongRow 82) && strongRow 83) = true
  simp only [row78,row79,row80,row81,row82,row83,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
