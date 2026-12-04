import V5WeightedBlock00
import V5WeightedBlock01
import V5WeightedBlock02
import V5WeightedBlock03
import V5WeightedBlock04
import V5WeightedBlock05
import V5WeightedBlock06
import V5WeightedBlock07
import V5WeightedBlock08
import V5WeightedBlock09
import V5WeightedBlock10
import V5WeightedBlock11
import V5WeightedBlock12
import V5WeightedBlock13
import V5WeightedBlock14
import V5WeightedBlock15
import V5WeightedBlock16
import V5WeightedBlock17
import V5WeightedBlock18
import V5WeightedBlock19
import V5WeightedBlock20
import V5WeightedBlock21
import V5WeightedBlock22
import V5WeightedBlock23
import V5WeightedBlock24
import V5WeightedBlock25
import V5WeightedBlock26
import V5WeightedBlock27
import V5WeightedBlock28
import V5WeightedBlock29
import V5WeightedBlock30
import V5WeightedBlock31
import V5WeightedBlock32
import V5WeightedBlock33
import V5WeightedBlock34
import V5WeightedBlock35
import V5WeightedBlock36
import V5WeightedBlock37
import V5WeightedBlock38
import V5WeightedBlock39
import V5WeightedBlock40
import V5WeightedBlock41
import V5WeightedBlock42
import V5WeightedBlock43
import V5WeightedBlock44
import V5WeightedBlock45
import V5WeightedBlock46
import V5WeightedBlock47
import V5WeightedBlock48
import V5WeightedBlock49
import V5WeightedBlock50
import V5WeightedBlock51
import V5WeightedBlock52
import V5WeightedBlock53
import V5WeightedBlock54
import V5WeightedBlock55
import V5WeightedBlock56
import V5WeightedBlock57
import V5WeightedBlock58
import V5WeightedBlock59
import V5ThetaSharp

namespace JacobsthalFormal.V5Transfer.Extension
set_option maxHeartbeats 0
set_option maxRecDepth 200000
noncomputable section
attribute [local irreducible] primePowerCorrection primeThetaSummatory
theorem weighted_extension :
    (55423725/10^15:ℝ)≤primePowerCorrection 3602000-primePowerCorrection 3001999 ∧
      primePowerCorrection 3602000-primePowerCorrection 3001999≤(55423726/10^15:ℝ) := by
  constructor
  · linarith only [interval_00.1, interval_01.1, interval_02.1, interval_03.1, interval_04.1, interval_05.1, interval_06.1, interval_07.1, interval_08.1, interval_09.1, interval_10.1, interval_11.1, interval_12.1, interval_13.1, interval_14.1, interval_15.1, interval_16.1, interval_17.1, interval_18.1, interval_19.1, interval_20.1, interval_21.1, interval_22.1, interval_23.1, interval_24.1, interval_25.1, interval_26.1, interval_27.1, interval_28.1, interval_29.1, interval_30.1, interval_31.1, interval_32.1, interval_33.1, interval_34.1, interval_35.1, interval_36.1, interval_37.1, interval_38.1, interval_39.1, interval_40.1, interval_41.1, interval_42.1, interval_43.1, interval_44.1, interval_45.1, interval_46.1, interval_47.1, interval_48.1, interval_49.1, interval_50.1, interval_51.1, interval_52.1, interval_53.1, interval_54.1, interval_55.1, interval_56.1, interval_57.1, interval_58.1, interval_59.1]
  · linarith only [interval_00.2, interval_01.2, interval_02.2, interval_03.2, interval_04.2, interval_05.2, interval_06.2, interval_07.2, interval_08.2, interval_09.2, interval_10.2, interval_11.2, interval_12.2, interval_13.2, interval_14.2, interval_15.2, interval_16.2, interval_17.2, interval_18.2, interval_19.2, interval_20.2, interval_21.2, interval_22.2, interval_23.2, interval_24.2, interval_25.2, interval_26.2, interval_27.2, interval_28.2, interval_29.2, interval_30.2, interval_31.2, interval_32.2, interval_33.2, interval_34.2, interval_35.2, interval_36.2, interval_37.2, interval_38.2, interval_39.2, interval_40.2, interval_41.2, interval_42.2, interval_43.2, interval_44.2, interval_45.2, interval_46.2, interval_47.2, interval_48.2, interval_49.2, interval_50.2, interval_51.2, interval_52.2, interval_53.2, interval_54.2, interval_55.2, interval_56.2, interval_57.2, interval_58.2, interval_59.2]
theorem theta_interval_00 : primeThetaSummatory 3012000-primeThetaSummatory 3001999≤(10143184818687380822212894278:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3002000) (len:=10001) (u:=10143184818687380822212894278) (ps:=primes_00) (by norm_num) (by norm_num) coverage_00 theta_00
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_01 : primeThetaSummatory 3022000-primeThetaSummatory 3012000≤(9832131870407327418663877720:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3012001) (len:=10000) (u:=9832131870407327418663877720) (ps:=primes_01) (by norm_num) (by norm_num) coverage_01 theta_01
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_02 : primeThetaSummatory 3032000-primeThetaSummatory 3022000≤(9819391995642464428355580652:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3022001) (len:=10000) (u:=9819391995642464428355580652) (ps:=primes_02) (by norm_num) (by norm_num) coverage_02 theta_02
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_03 : primeThetaSummatory 3042000-primeThetaSummatory 3032000≤(9881269660131980101099898240:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3032001) (len:=10000) (u:=9881269660131980101099898240) (ps:=primes_03) (by norm_num) (by norm_num) coverage_03 theta_03
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_04 : primeThetaSummatory 3052000-primeThetaSummatory 3042000≤(9823703069666491730795545384:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3042001) (len:=10000) (u:=9823703069666491730795545384) (ps:=primes_04) (by norm_num) (by norm_num) coverage_04 theta_04
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_05 : primeThetaSummatory 3062000-primeThetaSummatory 3052000≤(10049875090760579525436060984:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3052001) (len:=10000) (u:=10049875090760579525436060984) (ps:=primes_05) (by norm_num) (by norm_num) coverage_05 theta_05
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_06 : primeThetaSummatory 3072000-primeThetaSummatory 3062000≤(9962493183028675370817675092:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3062001) (len:=10000) (u:=9962493183028675370817675092) (ps:=primes_06) (by norm_num) (by norm_num) coverage_06 theta_06
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_07 : primeThetaSummatory 3082000-primeThetaSummatory 3072000≤(10323173208521610939453913538:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3072001) (len:=10000) (u:=10323173208521610939453913538) (ps:=primes_07) (by norm_num) (by norm_num) coverage_07 theta_07
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_08 : primeThetaSummatory 3092000-primeThetaSummatory 3082000≤(10205898565168232607019712750:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3082001) (len:=10000) (u:=10205898565168232607019712750) (ps:=primes_08) (by norm_num) (by norm_num) coverage_08 theta_08
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_09 : primeThetaSummatory 3102000-primeThetaSummatory 3092000≤(9460759789789962965341585716:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3092001) (len:=10000) (u:=9460759789789962965341585716) (ps:=primes_09) (by norm_num) (by norm_num) coverage_09 theta_09
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_10 : primeThetaSummatory 3112000-primeThetaSummatory 3102000≤(10270053372338548360658056304:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3102001) (len:=10000) (u:=10270053372338548360658056304) (ps:=primes_10) (by norm_num) (by norm_num) coverage_10 theta_10
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_11 : primeThetaSummatory 3122000-primeThetaSummatory 3112000≤(10212481317839269753378063528:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3112001) (len:=10000) (u:=10212481317839269753378063528) (ps:=primes_11) (by norm_num) (by norm_num) coverage_11 theta_11
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_12 : primeThetaSummatory 3132000-primeThetaSummatory 3122000≤(10035216230983510981867664384:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3122001) (len:=10000) (u:=10035216230983510981867664384) (ps:=primes_12) (by norm_num) (by norm_num) coverage_12 theta_12
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_13 : primeThetaSummatory 3142000-primeThetaSummatory 3132000≤(9693289621854478727322859632:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3132001) (len:=10000) (u:=9693289621854478727322859632) (ps:=primes_13) (by norm_num) (by norm_num) coverage_13 theta_13
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_14 : primeThetaSummatory 3152000-primeThetaSummatory 3142000≤(10069407122385422913583729482:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3142001) (len:=10000) (u:=10069407122385422913583729482) (ps:=primes_14) (by norm_num) (by norm_num) coverage_14 theta_14
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_15 : primeThetaSummatory 3162000-primeThetaSummatory 3152000≤(9921847431668832082578438318:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3152001) (len:=10000) (u:=9921847431668832082578438318) (ps:=primes_15) (by norm_num) (by norm_num) coverage_15 theta_15
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_16 : primeThetaSummatory 3172000-primeThetaSummatory 3162000≤(10283221932019897562439242312:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3162001) (len:=10000) (u:=10283221932019897562439242312) (ps:=primes_16) (by norm_num) (by norm_num) coverage_16 theta_16
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_17 : primeThetaSummatory 3182000-primeThetaSummatory 3172000≤(9806287481204317339807058820:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3172001) (len:=10000) (u:=9806287481204317339807058820) (ps:=primes_17) (by norm_num) (by norm_num) coverage_17 theta_17
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_18 : primeThetaSummatory 3192000-primeThetaSummatory 3182000≤(10287530913183125629442364568:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3182001) (len:=10000) (u:=10287530913183125629442364568) (ps:=primes_18) (by norm_num) (by norm_num) coverage_18 theta_18
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_19 : primeThetaSummatory 3202000-primeThetaSummatory 3192000≤(10334640171829243079719375644:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3192001) (len:=10000) (u:=10334640171829243079719375644) (ps:=primes_19) (by norm_num) (by norm_num) coverage_19 theta_19
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_20 : primeThetaSummatory 3212000-primeThetaSummatory 3202000≤(10276868143704690926202470868:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3202001) (len:=10000) (u:=10276868143704690926202470868) (ps:=primes_20) (by norm_num) (by norm_num) coverage_20 theta_20
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_21 : primeThetaSummatory 3222000-primeThetaSummatory 3212000≤(9964338251253442708263355194:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3212001) (len:=10000) (u:=9964338251253442708263355194) (ps:=primes_21) (by norm_num) (by norm_num) coverage_21 theta_21
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_22 : primeThetaSummatory 3232000-primeThetaSummatory 3222000≤(9996368843891732349048611984:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3222001) (len:=10000) (u:=9996368843891732349048611984) (ps:=primes_22) (by norm_num) (by norm_num) coverage_22 theta_22
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_23 : primeThetaSummatory 3242000-primeThetaSummatory 3232000≤(10208278343670747006557443400:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3232001) (len:=10000) (u:=10208278343670747006557443400) (ps:=primes_23) (by norm_num) (by norm_num) coverage_23 theta_23
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_24 : primeThetaSummatory 3252000-primeThetaSummatory 3242000≤(9910543711331609675729906868:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3242001) (len:=10000) (u:=9910543711331609675729906868) (ps:=primes_24) (by norm_num) (by norm_num) coverage_24 theta_24
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_25 : primeThetaSummatory 3262000-primeThetaSummatory 3252000≤(10032555911582010515178406278:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3252001) (len:=10000) (u:=10032555911582010515178406278) (ps:=primes_25) (by norm_num) (by norm_num) coverage_25 theta_25
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_26 : primeThetaSummatory 3272000-primeThetaSummatory 3262000≤(9884587843279917692817893356:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3262001) (len:=10000) (u:=9884587843279917692817893356) (ps:=primes_26) (by norm_num) (by norm_num) coverage_26 theta_26
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_27 : primeThetaSummatory 3282000-primeThetaSummatory 3272000≤(10096625690522297092370759370:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3272001) (len:=10000) (u:=10096625690522297092370759370) (ps:=primes_27) (by norm_num) (by norm_num) coverage_27 theta_27
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_28 : primeThetaSummatory 3292000-primeThetaSummatory 3282000≤(10188741252541266023733932214:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3282001) (len:=10000) (u:=10188741252541266023733932214) (ps:=primes_28) (by norm_num) (by norm_num) coverage_28 theta_28
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_29 : primeThetaSummatory 3302000-primeThetaSummatory 3292000≤(9470372452253248997950130644:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3292001) (len:=10000) (u:=9470372452253248997950130644) (ps:=primes_29) (by norm_num) (by norm_num) coverage_29 theta_29
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_30 : primeThetaSummatory 3312000-primeThetaSummatory 3302000≤(10267911756640624219081856468:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3302001) (len:=10000) (u:=10267911756640624219081856468) (ps:=primes_30) (by norm_num) (by norm_num) coverage_30 theta_30
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_31 : primeThetaSummatory 3322000-primeThetaSummatory 3312000≤(9789493653448460792388809696:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3312001) (len:=10000) (u:=9789493653448460792388809696) (ps:=primes_31) (by norm_num) (by norm_num) coverage_31 theta_31
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_32 : primeThetaSummatory 3332000-primeThetaSummatory 3322000≤(10076778001899376793037303544:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3322001) (len:=10000) (u:=10076778001899376793037303544) (ps:=primes_32) (by norm_num) (by norm_num) coverage_32 theta_32
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_33 : primeThetaSummatory 3342000-primeThetaSummatory 3332000≤(10018753536688302095078099056:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3332001) (len:=10000) (u:=10018753536688302095078099056) (ps:=primes_33) (by norm_num) (by norm_num) coverage_33 theta_33
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_34 : primeThetaSummatory 3352000-primeThetaSummatory 3342000≤(9900531750804592550827567566:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3342001) (len:=10000) (u:=9900531750804592550827567566) (ps:=primes_34) (by norm_num) (by norm_num) coverage_34 theta_34
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_35 : primeThetaSummatory 3362000-primeThetaSummatory 3352000≤(9511819896895302993397317372:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3352001) (len:=10000) (u:=9511819896895302993397317372) (ps:=primes_35) (by norm_num) (by norm_num) coverage_35 theta_35
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_36 : primeThetaSummatory 3372000-primeThetaSummatory 3362000≤(10250152121215054968604896008:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3362001) (len:=10000) (u:=10250152121215054968604896008) (ps:=primes_36) (by norm_num) (by norm_num) coverage_36 theta_36
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_37 : primeThetaSummatory 3382000-primeThetaSummatory 3372000≤(9906411312103320010042881254:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3372001) (len:=10000) (u:=9906411312103320010042881254) (ps:=primes_37) (by norm_num) (by norm_num) coverage_37 theta_37
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_38 : primeThetaSummatory 3392000-primeThetaSummatory 3382000≤(10254176170458835336195403354:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3382001) (len:=10000) (u:=10254176170458835336195403354) (ps:=primes_38) (by norm_num) (by norm_num) coverage_38 theta_38
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_39 : primeThetaSummatory 3402000-primeThetaSummatory 3392000≤(9925358556822722893358112538:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3392001) (len:=10000) (u:=9925358556822722893358112538) (ps:=primes_39) (by norm_num) (by norm_num) coverage_39 theta_39
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_40 : primeThetaSummatory 3412000-primeThetaSummatory 3402000≤(10333403573462110923010416754:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3402001) (len:=10000) (u:=10333403573462110923010416754) (ps:=primes_40) (by norm_num) (by norm_num) coverage_40 theta_40
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_41 : primeThetaSummatory 3422000-primeThetaSummatory 3412000≤(9853991452382727450128275030:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3412001) (len:=10000) (u:=9853991452382727450128275030) (ps:=primes_41) (by norm_num) (by norm_num) coverage_41 theta_41
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_42 : primeThetaSummatory 3432000-primeThetaSummatory 3422000≤(10051519294700609149840998012:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3422001) (len:=10000) (u:=10051519294700609149840998012) (ps:=primes_42) (by norm_num) (by norm_num) coverage_42 theta_42
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_43 : primeThetaSummatory 3442000-primeThetaSummatory 3432000≤(10384575008557042752400698838:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3432001) (len:=10000) (u:=10384575008557042752400698838) (ps:=primes_43) (by norm_num) (by norm_num) coverage_43 theta_43
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_44 : primeThetaSummatory 3452000-primeThetaSummatory 3442000≤(10085519553975308584404325632:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3442001) (len:=10000) (u:=10085519553975308584404325632) (ps:=primes_44) (by norm_num) (by norm_num) coverage_44 theta_44
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_45 : primeThetaSummatory 3462000-primeThetaSummatory 3452000≤(9650843296738136302381675626:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3452001) (len:=10000) (u:=9650843296738136302381675626) (ps:=primes_45) (by norm_num) (by norm_num) coverage_45 theta_45
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_46 : primeThetaSummatory 3472000-primeThetaSummatory 3462000≤(9788225587134670439839390778:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3462001) (len:=10000) (u:=9788225587134670439839390778) (ps:=primes_46) (by norm_num) (by norm_num) coverage_46 theta_46
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_47 : primeThetaSummatory 3482000-primeThetaSummatory 3472000≤(9684658458006146478219356050:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3472001) (len:=10000) (u:=9684658458006146478219356050) (ps:=primes_47) (by norm_num) (by norm_num) coverage_47 theta_47
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_48 : primeThetaSummatory 3492000-primeThetaSummatory 3482000≤(9671462227198713973890977930:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3482001) (len:=10000) (u:=9671462227198713973890977930) (ps:=primes_48) (by norm_num) (by norm_num) coverage_48 theta_48
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_49 : primeThetaSummatory 3502000-primeThetaSummatory 3492000≤(9718463681791671531659671862:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3492001) (len:=10000) (u:=9718463681791671531659671862) (ps:=primes_49) (by norm_num) (by norm_num) coverage_49 theta_49
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_50 : primeThetaSummatory 3512000-primeThetaSummatory 3502000≤(10112143504390392627802281746:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3502001) (len:=10000) (u:=10112143504390392627802281746) (ps:=primes_50) (by norm_num) (by norm_num) coverage_50 theta_50
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_51 : primeThetaSummatory 3522000-primeThetaSummatory 3512000≤(9887955487524369469195173920:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3512001) (len:=10000) (u:=9887955487524369469195173920) (ps:=primes_51) (by norm_num) (by norm_num) coverage_51 theta_51
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_52 : primeThetaSummatory 3532000-primeThetaSummatory 3522000≤(9633551253716478968055086198:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3522001) (len:=10000) (u:=9633551253716478968055086198) (ps:=primes_52) (by norm_num) (by norm_num) coverage_52 theta_52
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_53 : primeThetaSummatory 3542000-primeThetaSummatory 3532000≤(9876591308570041381914569038:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3532001) (len:=10000) (u:=9876591308570041381914569038) (ps:=primes_53) (by norm_num) (by norm_num) coverage_53 theta_53
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_54 : primeThetaSummatory 3552000-primeThetaSummatory 3542000≤(9878454328515555349607357438:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3542001) (len:=10000) (u:=9878454328515555349607357438) (ps:=primes_54) (by norm_num) (by norm_num) coverage_54 theta_54
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_55 : primeThetaSummatory 3562000-primeThetaSummatory 3552000≤(10000971298095533896259550514:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3552001) (len:=10000) (u:=10000971298095533896259550514) (ps:=primes_55) (by norm_num) (by norm_num) coverage_55 theta_55
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_56 : primeThetaSummatory 3572000-primeThetaSummatory 3562000≤(10259320006184877587183482044:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3562001) (len:=10000) (u:=10259320006184877587183482044) (ps:=primes_56) (by norm_num) (by norm_num) coverage_56 theta_56
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_57 : primeThetaSummatory 3582000-primeThetaSummatory 3572000≤(9702906957769357662815899490:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3572001) (len:=10000) (u:=9702906957769357662815899490) (ps:=primes_57) (by norm_num) (by norm_num) coverage_57 theta_57
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_58 : primeThetaSummatory 3592000-primeThetaSummatory 3582000≤(9991441770124656273548311070:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3582001) (len:=10000) (u:=9991441770124656273548311070) (ps:=primes_58) (by norm_num) (by norm_num) coverage_58 theta_58
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_interval_59 : primeThetaSummatory 3602000-primeThetaSummatory 3592000≤(10219741574231510495530054208:ℝ)/10^24 := by
  have h := segment_theta_upper (a:=3592001) (len:=10000) (u:=10219741574231510495530054208) (ps:=primes_59) (by norm_num) (by norm_num) coverage_59 theta_59
  simpa only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] using h
theorem theta_extension_upper : primeThetaSummatory 3602000-primeThetaSummatory 3001999≤599133 := by
  linarith only [theta_interval_00, theta_interval_01, theta_interval_02, theta_interval_03, theta_interval_04, theta_interval_05, theta_interval_06, theta_interval_07, theta_interval_08, theta_interval_09, theta_interval_10, theta_interval_11, theta_interval_12, theta_interval_13, theta_interval_14, theta_interval_15, theta_interval_16, theta_interval_17, theta_interval_18, theta_interval_19, theta_interval_20, theta_interval_21, theta_interval_22, theta_interval_23, theta_interval_24, theta_interval_25, theta_interval_26, theta_interval_27, theta_interval_28, theta_interval_29, theta_interval_30, theta_interval_31, theta_interval_32, theta_interval_33, theta_interval_34, theta_interval_35, theta_interval_36, theta_interval_37, theta_interval_38, theta_interval_39, theta_interval_40, theta_interval_41, theta_interval_42, theta_interval_43, theta_interval_44, theta_interval_45, theta_interval_46, theta_interval_47, theta_interval_48, theta_interval_49, theta_interval_50, theta_interval_51, theta_interval_52, theta_interval_53, theta_interval_54, theta_interval_55, theta_interval_56, theta_interval_57, theta_interval_58, theta_interval_59]
theorem theta_3602000_sharp : supportCumulative primeThetaWeight 3602000<3599188 := by
  have h := SharpTheta.theta_3001999_upper
  rw [←primeThetaSummatory_eq_cumulative] at h ⊢
  linarith only [theta_extension_upper,h]

theorem weighted_prefix_3602000 :
    (755366333202821/10^15:ℝ)≤primePowerCorrection 3602000 ∧
      primePowerCorrection 3602000≤(755366333202823/10^15:ℝ) := by
  have h := Pass18.Weighted.weighted_prefix_sharp
  have e := weighted_extension
  constructor <;> linarith only [h.1,h.2,e.1,e.2]
end
end JacobsthalFormal.V5Transfer.Extension
