import Pass90SmallChunksData

namespace TwinBrunSieve.Certificate90SmallPure
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000
private theorem row120 : strongRow 120=true := by
  have h0 : sum 120 0=0 := rfl
  have h25 : sum 120 25=106265395623018 := sum_step h0 (by decide +kernel : part 120 0 25=106265395623018)
  have h50 : sum 120 50=198291625493744 := sum_step h25 (by decide +kernel : part 120 25 25=92026229870726)
  have h75 : sum 120 75=271298592619962 := sum_step h50 (by decide +kernel : part 120 50 25=73006967126218)
  have h100 : sum 120 100=324044873584696 := sum_step h75 (by decide +kernel : part 120 75 25=52746280964734)
  have h125 : sum 120 125=358297428475812 := sum_step h100 (by decide +kernel : part 120 100 25=34252554891116)
  have h150 : sum 120 150=377808197748582 := sum_step h125 (by decide +kernel : part 120 125 25=19510769272770)
  have h175 : sum 120 175=387103832396641 := sum_step h150 (by decide +kernel : part 120 150 25=9295634648059)
  have h200 : sum 120 200=390449247691937 := sum_step h175 (by decide +kernel : part 120 175 25=3345415295296)
  have h225 : sum 120 225=391129445181153 := sum_step h200 (by decide +kernel : part 120 200 25=680197489216)
  have h250 : sum 120 250=391216655427758 := sum_step h225 (by decide +kernel : part 120 225 25=87210246605)
  have h275 : sum 120 275=391703792430824 := sum_step h250 (by decide +kernel : part 120 250 25=487137003066)
  have h300 : sum 120 300=392575631909334 := sum_step h275 (by decide +kernel : part 120 275 25=871839478510)
  have h325 : sum 120 325=393478354173424 := sum_step h300 (by decide +kernel : part 120 300 25=902722264090)
  have h350 : sum 120 350=394102676362932 := sum_step h325 (by decide +kernel : part 120 325 25=624322189508)
  have h375 : sum 120 375=394366976926332 := sum_step h350 (by decide +kernel : part 120 350 25=264300563400)
  have h400 : sum 120 400=394406270676589 := sum_step h375 (by decide +kernel : part 120 375 25=39293750257)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row121 : strongRow 121=true := by
  have h0 : sum 121 0=0 := rfl
  have h25 : sum 121 25=106775272080915 := sum_step h0 (by decide +kernel : part 121 0 25=106775272080915)
  have h50 : sum 121 50=199216934337603 := sum_step h25 (by decide +kernel : part 121 25 25=92441662256688)
  have h75 : sum 121 75=272498952278541 := sum_step h50 (by decide +kernel : part 121 50 25=73282017940938)
  have h100 : sum 121 100=325368616493953 := sum_step h75 (by decide +kernel : part 121 75 25=52869664215412)
  have h125 : sum 121 125=359623512462659 := sum_step h100 (by decide +kernel : part 121 100 25=34254895968706)
  have h150 : sum 121 150=379067402934157 := sum_step h125 (by decide +kernel : part 121 125 25=19443890471498)
  have h175 : sum 121 175=388278624090399 := sum_step h150 (by decide +kernel : part 121 150 25=9211221156242)
  have h200 : sum 121 200=391560063540907 := sum_step h175 (by decide +kernel : part 121 175 25=3281439450508)
  have h225 : sum 121 225=392209355669691 := sum_step h200 (by decide +kernel : part 121 200 25=649292128784)
  have h250 : sum 121 250=392301925459488 := sum_step h225 (by decide +kernel : part 121 225 25=92569789797)
  have h275 : sum 121 275=392813556585037 := sum_step h250 (by decide +kernel : part 121 250 25=511631125549)
  have h300 : sum 121 300=393710347412528 := sum_step h275 (by decide +kernel : part 121 275 25=896790827491)
  have h325 : sum 121 325=394629658020171 := sum_step h300 (by decide +kernel : part 121 300 25=919310607643)
  have h350 : sum 121 350=395260709471786 := sum_step h325 (by decide +kernel : part 121 325 25=631051451615)
  have h375 : sum 121 375=395526092587612 := sum_step h350 (by decide +kernel : part 121 350 25=265383115826)
  have h400 : sum 121 400=395565306580551 := sum_step h375 (by decide +kernel : part 121 375 25=39213992939)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row122 : strongRow 122=true := by
  have h0 : sum 122 0=0 := rfl
  have h25 : sum 122 25=107281780378608 := sum_step h0 (by decide +kernel : part 122 0 25=107281780378608)
  have h50 : sum 122 50=200125299728968 := sum_step h25 (by decide +kernel : part 122 25 25=92843519350360)
  have h75 : sum 122 75=273656197322767 := sum_step h50 (by decide +kernel : part 122 50 25=73530897593799)
  have h100 : sum 122 100=326627702849484 := sum_step h75 (by decide +kernel : part 122 75 25=52971505526717)
  have h125 : sum 122 125=360860027721990 := sum_step h100 (by decide +kernel : part 122 100 25=34232324872506)
  have h150 : sum 122 150=380227392767405 := sum_step h125 (by decide +kernel : part 122 125 25=19367365045415)
  have h175 : sum 122 175=389344018820116 := sum_step h150 (by decide +kernel : part 122 150 25=9116626052711)
  have h200 : sum 122 200=392555932033584 := sum_step h175 (by decide +kernel : part 122 175 25=3211913213468)
  have h225 : sum 122 225=393173690416147 := sum_step h200 (by decide +kernel : part 122 200 25=617758382563)
  have h250 : sum 122 250=393272787784508 := sum_step h225 (by decide +kernel : part 122 225 25=99097368361)
  have h275 : sum 122 275=393810515146182 := sum_step h250 (by decide +kernel : part 122 250 25=537727361674)
  have h300 : sum 122 300=394733707791961 := sum_step h275 (by decide +kernel : part 122 275 25=923192645779)
  have h325 : sum 122 325=395670110209106 := sum_step h300 (by decide +kernel : part 122 300 25=936402417145)
  have h350 : sum 122 350=396307845038723 := sum_step h325 (by decide +kernel : part 122 325 25=637734829617)
  have h375 : sum 122 375=396574301473633 := sum_step h350 (by decide +kernel : part 122 350 25=266456434910)
  have h400 : sum 122 400=396613417182149 := sum_step h375 (by decide +kernel : part 122 375 25=39115708516)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row123 : strongRow 123=true := by
  have h0 : sum 123 0=0 := rfl
  have h25 : sum 123 25=107787671474806 := sum_step h0 (by decide +kernel : part 123 0 25=107787671474806)
  have h50 : sum 123 50=201037300098011 := sum_step h25 (by decide +kernel : part 123 25 25=93249628623205)
  have h75 : sum 123 75=274823503526077 := sum_step h50 (by decide +kernel : part 123 50 25=73786203428066)
  have h100 : sum 123 100=327888798132513 := sum_step h75 (by decide +kernel : part 123 75 25=53065294606436)
  have h125 : sum 123 125=362115099170024 := sum_step h100 (by decide +kernel : part 123 100 25=34226301037511)
  have h150 : sum 123 150=381394122727282 := sum_step h125 (by decide +kernel : part 123 125 25=19279023557258)
  have h175 : sum 123 175=390417220694006 := sum_step h150 (by decide +kernel : part 123 150 25=9023097966724)
  have h200 : sum 123 200=393562643422837 := sum_step h175 (by decide +kernel : part 123 175 25=3145422728831)
  have h225 : sum 123 225=394148981088912 := sum_step h200 (by decide +kernel : part 123 200 25=586337666075)
  have h250 : sum 123 250=394256140635191 := sum_step h225 (by decide +kernel : part 123 225 25=107159546279)
  have h275 : sum 123 275=394820178495837 := sum_step h250 (by decide +kernel : part 123 250 25=564037860646)
  have h300 : sum 123 300=395769913671393 := sum_step h275 (by decide +kernel : part 123 275 25=949735175556)
  have h325 : sum 123 325=396723107475379 := sum_step h300 (by decide +kernel : part 123 300 25=953193803986)
  have h350 : sum 123 350=397367472080434 := sum_step h325 (by decide +kernel : part 123 325 25=644364605055)
  have h375 : sum 123 375=397634858095077 := sum_step h350 (by decide +kernel : part 123 350 25=267386014643)
  have h400 : sum 123 400=397673860414200 := sum_step h375 (by decide +kernel : part 123 375 25=39002319123)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row124 : strongRow 124=true := by
  have h0 : sum 124 0=0 := rfl
  have h25 : sum 124 25=108290413587909 := sum_step h0 (by decide +kernel : part 124 0 25=108290413587909)
  have h50 : sum 124 50=201932855356031 := sum_step h25 (by decide +kernel : part 124 25 25=93642441768122)
  have h75 : sum 124 75=275953745458716 := sum_step h50 (by decide +kernel : part 124 50 25=74020890102685)
  have h100 : sum 124 100=329104622400490 := sum_step h75 (by decide +kernel : part 124 75 25=53150876941774)
  have h125 : sum 124 125=363292708530810 := sum_step h100 (by decide +kernel : part 124 100 25=34188086130320)
  have h150 : sum 124 150=382478918267752 := sum_step h125 (by decide +kernel : part 124 125 25=19186209736942)
  have h175 : sum 124 175=391403894272618 := sum_step h150 (by decide +kernel : part 124 150 25=8924976004866)
  have h200 : sum 124 200=394475084588287 := sum_step h175 (by decide +kernel : part 124 175 25=3071190315669)
  have h225 : sum 124 225=395030381972916 := sum_step h200 (by decide +kernel : part 124 200 25=555297384629)
  have h250 : sum 124 250=395146608632351 := sum_step h225 (by decide +kernel : part 124 225 25=116226659435)
  have h275 : sum 124 275=395738995322758 := sum_step h250 (by decide +kernel : part 124 250 25=592386690407)
  have h300 : sum 124 300=396716078356096 := sum_step h275 (by decide +kernel : part 124 275 25=977083033338)
  have h325 : sum 124 325=397686352815812 := sum_step h300 (by decide +kernel : part 124 300 25=970274459716)
  have h350 : sum 124 350=398337324148583 := sum_step h325 (by decide +kernel : part 124 325 25=650971332771)
  have h375 : sum 124 375=398605597139862 := sum_step h350 (by decide +kernel : part 124 350 25=268272991279)
  have h400 : sum 124 400=398644467935115 := sum_step h375 (by decide +kernel : part 124 375 25=38870795253)
  unfold strongRow
  rw [h400]
  decide +kernel
private theorem row125 : strongRow 125=true := by
  have h0 : sum 125 0=0 := rfl
  have h25 : sum 125 25=108802576380540 := sum_step h0 (by decide +kernel : part 125 0 25=108802576380540)
  have h50 : sum 125 50=202857595705761 := sum_step h25 (by decide +kernel : part 125 25 25=94055019325221)
  have h75 : sum 125 75=277139122011413 := sum_step h50 (by decide +kernel : part 125 50 25=74281526305652)
  have h100 : sum 125 100=330402554046217 := sum_step h75 (by decide +kernel : part 125 75 25=53263432034804)
  have h125 : sum 125 125=364582166977959 := sum_step h100 (by decide +kernel : part 125 100 25=34179612931742)
  have h150 : sum 125 150=383688935845904 := sum_step h125 (by decide +kernel : part 125 125 25=19106768867945)
  have h175 : sum 125 175=392528876568330 := sum_step h150 (by decide +kernel : part 125 150 25=8839940722426)
  have h200 : sum 125 200=395534422259160 := sum_step h175 (by decide +kernel : part 125 175 25=3005545690830)
  have h225 : sum 125 225=396061301390811 := sum_step h200 (by decide +kernel : part 125 200 25=526879131651)
  have h250 : sum 125 250=396187491279851 := sum_step h225 (by decide +kernel : part 125 225 25=126189889040)
  have h275 : sum 125 275=396806937359926 := sum_step h250 (by decide +kernel : part 125 250 25=619446080075)
  have h300 : sum 125 300=397810271511851 := sum_step h275 (by decide +kernel : part 125 275 25=1003334151925)
  have h325 : sum 125 325=398796932888375 := sum_step h300 (by decide +kernel : part 125 300 25=986661376524)
  have h350 : sum 125 350=399454019524121 := sum_step h325 (by decide +kernel : part 125 325 25=657086635746)
  have h375 : sum 125 375=399723057226127 := sum_step h350 (by decide +kernel : part 125 350 25=269037702006)
  have h400 : sum 125 400=399761786677288 := sum_step h375 (by decide +kernel : part 125 375 25=38729451161)
  unfold strongRow
  rw [h400]
  decide +kernel
theorem packedRows120 : rows 120 6=true := by
  change ((((((true && strongRow 120) && strongRow 121) && strongRow 122) && strongRow 123) && strongRow 124) && strongRow 125) = true
  simp only [row120,row121,row122,row123,row124,row125,Bool.and_self]
end TwinBrunSieve.Certificate90SmallPure
