import Pass88Knot
import Pass88Witness
import Pass88Cell13

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors655 : List (List ℕ) := [[],[7,59],[],[5,83],[],[],[],[419],[],[421],[],[],[],[5,5,17],[],[7,61],[],[],[],[431],[],[433],[],[],[],[19,23],[],[439],[],[],[],[443],[],[5,89],[],[],[],[449],[],[11,41],[],[],[],[5,7,13],[],[457],[],[],[],[461],[],[463],[],[],[],[467],[],[7,67],[],[],[],[11,43],[],[5,5,19],[],[],[],[479],[],[13,37],[],[],[],[5,97],[],[487],[],[],[],[491],[],[17,29],[],[],[],[7,71],[],[499],[],[],[],[503],[],[5,101],[],[],[],[509],[],[7,73],[],[],[],[5,103],[],[11,47],[],[],[],[521],[],[523],[],[],[],[17,31],[],[23,23],[],[],[],[13,41],[],[5,107],[],[],[],[7,7,11],[],[541],[],[],[],[5,109],[],[547],[],[],[],[19,29],[],[7,79],[],[],[],[557],[],[13,43],[],[],[],[563],[],[5,113],[],[],[],[569],[],[571],[],[],[],[5,5,23],[],[577],[],[],[],[7,83],[],[11,53],[],[],[],[587],[],[19,31],[],[],[],[593],[],[5,7,17],[],[],[],[599],[],[601],[],[],[],[5,11,11],[],[607],[],[],[],[13,47],[],[613],[],[],[],[617],[],[619],[],[],[],[7,89],[],[5,5,5,5],[],[],[],[17,37],[],[631],[],[],[],[5,127],[],[7,7,13],[],[],[],[641],[],[643],[],[],[],[647],[],[11,59],[],[],[],[653],[],[5,131]]
private theorem piece655 : blockSum massUnits (1+411) 244 = 5960894808014164 := by
  have ht := weightTally_sound factors655 (1+411) 0 5960894808014164 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors655.length=244 by decide +kernel] using ht
theorem block411to655 : blockSum massUnits (1+411) 244 = 5960894808014164 :=
  (blockSum_add massUnits (1+411) 0 244).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+411) 0 = 0) piece655)
theorem massAt655 : blockSum massUnits 1 655 = 65130923966335616 :=
  (blockSum_add massUnits 1 411 244).trans (congrArg₂ (·+·) massAt411 block411to655)
private theorem logAt655 : (4052897/625000:ℝ) ≤ Real.log (655:ℝ) ∧ Real.log (655:ℝ) ≤ (64846353/10000000:ℝ) := by
  have h := rational_log_certificate (x:=655) (q:=655/(2^9)) (lo:=(4052897/625000)) (hi:=(64846353/10000000)) 9 14
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt655 : (25515806170570072952657/3906250000000000000000:ℝ) ≤ actualSievePolynomialAt 655 ∧ actualSievePolynomialAt 655 ≤ (163302679199430375797637137/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (4052897/625000:ℝ)) logAt655.1 logAt655.2 using 1 <;> norm_num
theorem errorThrough655 {u : ℝ} (h1 : 1≤u) (h2 : u≤655) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤411
  · exact errorThrough411 h1 ha
  have al : (411:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 411) al h2
  · have hm := (mass_scaled 411 _ massAt411).1
    have hp := polynomialAt655.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 655 _ massAt655).2
    have hp := polynomialAt411.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
