import Pass88Knot
import Pass88Witness
import Pass88Cell14

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors911 : List (List ℕ) := [[],[],[],[659],[],[661],[],[],[],[5,7,19],[],[23,29],[],[],[],[11,61],[],[673],[],[],[],[677],[],[7,97],[],[],[],[683],[],[5,137],[],[],[],[13,53],[],[691],[],[],[],[5,139],[],[17,41],[],[],[],[701],[],[19,37],[],[],[],[7,101],[],[709],[],[],[],[23,31],[],[5,11,13],[],[],[],[719],[],[7,103],[],[],[],[5,5,29],[],[727],[],[],[],[17,43],[],[733],[],[],[],[11,67],[],[739],[],[],[],[743],[],[5,149],[],[],[],[7,107],[],[751],[],[],[],[5,151],[],[757],[],[],[],[761],[],[7,109],[],[],[],[13,59],[],[769],[],[],[],[773],[],[5,5,31],[],[],[],[19,41],[],[11,71],[],[],[],[5,157],[],[787],[],[],[],[7,113],[],[13,61],[],[],[],[797],[],[17,47],[],[],[],[11,73],[],[5,7,23],[],[],[],[809],[],[811],[],[],[],[5,163],[],[19,43],[],[],[],[821],[],[823],[],[],[],[827],[],[829],[],[],[],[7,7,17],[],[5,167],[],[],[],[839],[],[29,29],[],[],[],[5,13,13],[],[7,11,11],[],[],[],[23,37],[],[853],[],[],[],[857],[],[859],[],[],[],[863],[],[5,173],[],[],[],[11,79],[],[13,67],[],[],[],[5,5,5,7],[],[877],[],[],[],[881],[],[883],[],[],[],[887],[],[7,127],[],[],[],[19,47],[],[5,179],[],[],[],[29,31],[],[17,53],[],[],[],[5,181],[],[907],[],[],[],[911]]
private theorem piece911 : blockSum massUnits (1+655) 256 = 4480829860515798 := by
  have ht := weightTally_sound factors911 (1+655) 0 4480829860515798 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors911.length=256 by decide +kernel] using ht
private theorem block655to911 : blockSum massUnits (1+655) 256 = 4480829860515798 :=
  (blockSum_add massUnits (1+655) 0 256).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+655) 0 = 0) piece911)
private def factors1043 : List (List ℕ) := [[],[11,83],[],[],[],[7,131],[],[919],[],[],[],[13,71],[],[5,5,37],[],[],[],[929],[],[7,7,19],[],[],[],[5,11,17],[],[937],[],[],[],[941],[],[23,41],[],[],[],[947],[],[13,73],[],[],[],[953],[],[5,191],[],[],[],[7,137],[],[31,31],[],[],[],[5,193],[],[967],[],[],[],[971],[],[7,139],[],[],[],[977],[],[11,89],[],[],[],[983],[],[5,197],[],[],[],[23,43],[],[991],[],[],[],[5,199],[],[997],[],[],[],[7,11,13],[],[17,59],[],[],[],[19,53],[],[1009],[],[],[],[1013],[],[5,7,29],[],[],[],[1019],[],[1021],[],[],[],[5,5,41],[],[13,79],[],[],[],[1031],[],[1033],[],[],[],[17,61],[],[1039],[],[],[],[7,149]]
private theorem piece1043 : blockSum massUnits (1+911) 132 = 1945609748881836 := by
  have ht := weightTally_sound factors1043 (1+911) 0 1945609748881836 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors1043.length=132 by decide +kernel] using ht
theorem block655to1043 : blockSum massUnits (1+655) 388 = 6426439609397634 :=
  (blockSum_add massUnits (1+655) 256 132).trans (congrArg₂ (·+·) block655to911 piece1043)
theorem massAt1043 : blockSum massUnits 1 1043 = 71557363575733250 :=
  (blockSum_add massUnits 1 655 388).trans (congrArg₂ (·+·) massAt655 block655to1043)
private theorem logAt1043 : (17374641/2500000:ℝ) ≤ Real.log (1043:ℝ) ∧ Real.log (1043:ℝ) ≤ (13899713/2000000:ℝ) := by
  have h := rational_log_certificate (x:=1043) (q:=1043/(2^10)) (lo:=(17374641/2500000)) (hi:=(13899713/2000000)) 10 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt1043 : (447921949587544093770613/62500000000000000000000:ℝ) ≤ actualSievePolynomialAt 1043 ∧ actualSievePolynomialAt 1043 ≤ (7166812239679360394760817/1000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (17374641/2500000:ℝ)) logAt1043.1 logAt1043.2 using 1 <;> norm_num
theorem errorThrough1043 {u : ℝ} (h1 : 1≤u) (h2 : u≤1043) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤655
  · exact errorThrough655 h1 ha
  have al : (655:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 655) al h2
  · have hm := (mass_scaled 655 _ massAt655).1
    have hp := polynomialAt1043.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 1043 _ massAt1043).2
    have hp := polynomialAt655.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
