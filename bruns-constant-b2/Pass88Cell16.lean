import Pass88Knot
import Pass88Witness
import Pass88Cell15

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors1299 : List (List ℕ) := [[],[5,11,19],[],[],[],[1049],[],[1051],[],[],[],[5,211],[],[7,151],[],[],[],[1061],[],[1063],[],[],[],[11,97],[],[1069],[],[],[],[29,37],[],[5,5,43],[],[],[],[13,83],[],[23,47],[],[],[],[5,7,31],[],[1087],[],[],[],[1091],[],[1093],[],[],[],[1097],[],[7,157],[],[],[],[1103],[],[5,13,17],[],[],[],[1109],[],[11,101],[],[],[],[5,223],[],[1117],[],[],[],[19,59],[],[1123],[],[],[],[7,7,23],[],[1129],[],[],[],[11,103],[],[5,227],[],[],[],[17,67],[],[7,163],[],[],[],[5,229],[],[31,37],[],[],[],[1151],[],[1153],[],[],[],[13,89],[],[19,61],[],[],[],[1163],[],[5,233],[],[],[],[7,167],[],[1171],[],[],[],[5,5,47],[],[11,107],[],[],[],[1181],[],[7,13,13],[],[],[],[1187],[],[29,41],[],[],[],[1193],[],[5,239],[],[],[],[11,109],[],[1201],[],[],[],[5,241],[],[17,71],[],[],[],[7,173],[],[1213],[],[],[],[1217],[],[23,53],[],[],[],[1223],[],[5,5,7,7],[],[],[],[1229],[],[1231],[],[],[],[5,13,19],[],[1237],[],[],[],[17,73],[],[11,113],[],[],[],[29,43],[],[1249],[],[],[],[7,179],[],[5,251],[],[],[],[1259],[],[13,97],[],[],[],[5,11,23],[],[7,181],[],[],[],[31,41],[],[19,67],[],[],[],[1277],[],[1279],[],[],[],[1283],[],[5,257],[],[],[],[1289],[],[1291],[],[],[],[5,7,37],[],[1297],[],[]]
private theorem piece1299 : blockSum massUnits (1+1043) 256 = 3321583771080284 := by
  have ht := weightTally_sound factors1299 (1+1043) 0 3321583771080284 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors1299.length=256 by decide +kernel] using ht
private theorem block1043to1299 : blockSum massUnits (1+1043) 256 = 3321583771080284 :=
  (blockSum_add massUnits (1+1043) 0 256).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+1043) 0 = 0) piece1299)
private def factors1555 : List (List ℕ) := [[],[1301],[],[1303],[],[],[],[1307],[],[7,11,17],[],[],[],[13,101],[],[5,263],[],[],[],[1319],[],[1321],[],[],[],[5,5,53],[],[1327],[],[],[],[11,11,11],[],[31,43],[],[],[],[7,191],[],[13,103],[],[],[],[17,79],[],[5,269],[],[],[],[19,71],[],[7,193],[],[],[],[5,271],[],[23,59],[],[],[],[1361],[],[29,47],[],[],[],[1367],[],[37,37],[],[],[],[1373],[],[5,5,5,11],[],[],[],[7,197],[],[1381],[],[],[],[5,277],[],[19,73],[],[],[],[13,107],[],[7,199],[],[],[],[11,127],[],[1399],[],[],[],[23,61],[],[5,281],[],[],[],[1409],[],[17,83],[],[],[],[5,283],[],[13,109],[],[],[],[7,7,29],[],[1423],[],[],[],[1427],[],[1429],[],[],[],[1433],[],[5,7,41],[],[],[],[1439],[],[11,131],[],[],[],[5,17,17],[],[1447],[],[],[],[1451],[],[1453],[],[],[],[31,47],[],[1459],[],[],[],[7,11,19],[],[5,293],[],[],[],[13,113],[],[1471],[],[],[],[5,5,59],[],[7,211],[],[],[],[1481],[],[1483],[],[],[],[1487],[],[1489],[],[],[],[1493],[],[5,13,23],[],[],[],[1499],[],[19,79],[],[],[],[5,7,43],[],[11,137],[],[],[],[1511],[],[17,89],[],[],[],[37,41],[],[7,7,31],[],[],[],[1523],[],[5,5,61],[],[],[],[11,139],[],[1531],[],[],[],[5,307],[],[29,53],[],[],[],[23,67],[],[1543],[],[],[],[7,13,17],[],[1549],[],[],[],[1553],[],[5,311]]
private theorem piece1555 : blockSum massUnits (1+1299) 256 = 2565840541911565 := by
  have ht := weightTally_sound factors1555 (1+1299) 0 2565840541911565 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors1555.length=256 by decide +kernel] using ht
private theorem block1043to1555 : blockSum massUnits (1+1043) 512 = 5887424312991849 :=
  (blockSum_add massUnits (1+1043) 256 256).trans (congrArg₂ (·+·) block1043to1299 piece1555)
private def factors1661 : List (List ℕ) := [[],[],[],[1559],[],[7,223],[],[],[],[5,313],[],[1567],[],[],[],[1571],[],[11,11,13],[],[],[],[19,83],[],[1579],[],[],[],[1583],[],[5,317],[],[],[],[7,227],[],[37,43],[],[],[],[5,11,29],[],[1597],[],[],[],[1601],[],[7,229],[],[],[],[1607],[],[1609],[],[],[],[1613],[],[5,17,19],[],[],[],[1619],[],[1621],[],[],[],[5,5,5,13],[],[1627],[],[],[],[7,233],[],[23,71],[],[],[],[1637],[],[11,149],[],[],[],[31,53],[],[5,7,47],[],[],[],[17,97],[],[13,127],[],[],[],[5,331],[],[1657],[],[],[],[11,151]]
private theorem piece1661 : blockSum massUnits (1+1555) 106 = 1016406146423599 := by
  have ht := weightTally_sound factors1661 (1+1555) 0 1016406146423599 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors1661.length=106 by decide +kernel] using ht
theorem block1043to1661 : blockSum massUnits (1+1043) 618 = 6903830459415448 :=
  (blockSum_add massUnits (1+1043) 512 106).trans (congrArg₂ (·+·) block1043to1555 piece1661)
theorem massAt1661 : blockSum massUnits 1 1661 = 78461194035148698 :=
  (blockSum_add massUnits 1 1043 618).trans (congrArg₂ (·+·) massAt1043 block1043to1661)
private theorem logAt1661 : (74151751/10000000:ℝ) ≤ Real.log (1661:ℝ) ∧ Real.log (1661:ℝ) ≤ (9268969/1250000:ℝ) := by
  have h := rational_log_certificate (x:=1661) (q:=1661/(2^11)) (lo:=(74151751/10000000)) (hi:=(9268969/1250000)) 11 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt1661 : (7828918034243877792676373/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 1661 ∧ actualSievePolynomialAt 1661 ≤ (3058195057682852038169873/390625000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (74151751/10000000:ℝ)) logAt1661.1 logAt1661.2 using 1 <;> norm_num
theorem errorThrough1661 {u : ℝ} (h1 : 1≤u) (h2 : u≤1661) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤1043
  · exact errorThrough1043 h1 ha
  have al : (1043:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 1043) al h2
  · have hm := (mass_scaled 1043 _ massAt1043).1
    have hp := polynomialAt1661.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 1661 _ massAt1661).2
    have hp := polynomialAt1043.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
