import Pass88Knot
import Pass88Witness
import Pass88Cell12

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors411 : List (List ℕ) := [[7,37],[],[],[],[263],[],[5,53],[],[],[],[269],[],[271],[],[],[],[5,5,11],[],[277],[],[],[],[281],[],[283],[],[],[],[7,41],[],[17,17],[],[],[],[293],[],[5,59],[],[],[],[13,23],[],[7,43],[],[],[],[5,61],[],[307],[],[],[],[311],[],[313],[],[],[],[317],[],[11,29],[],[],[],[17,19],[],[5,5,13],[],[],[],[7,47],[],[331],[],[],[],[5,67],[],[337],[],[],[],[11,31],[],[7,7,7],[],[],[],[347],[],[349],[],[],[],[353],[],[5,71],[],[],[],[359],[],[19,19],[],[],[],[5,73],[],[367],[],[],[],[7,53],[],[373],[],[],[],[13,29],[],[379],[],[],[],[383],[],[5,7,11],[],[],[],[389],[],[17,23],[],[],[],[5,79],[],[397],[],[],[],[401],[],[13,31],[],[],[],[11,37],[],[409],[],[]]
private theorem piece411 : blockSum massUnits (1+258) 153 = 5731871937334322 := by
  have ht := weightTally_sound factors411 (1+258) 0 5731871937334322 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors411.length=153 by decide +kernel] using ht
theorem block258to411 : blockSum massUnits (1+258) 153 = 5731871937334322 :=
  (blockSum_add massUnits (1+258) 0 153).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+258) 0 = 0) piece411)
theorem massAt411 : blockSum massUnits 1 411 = 59170029158321452 :=
  (blockSum_add massUnits 1 258 153).trans (congrArg₂ (·+·) massAt258 block258to411)
private theorem logAt411 : (15046483/2500000:ℝ) ≤ Real.log (411:ℝ) ∧ Real.log (411:ℝ) ≤ (60185933/10000000:ℝ) := by
  have h := rational_log_certificate (x:=411) (q:=411/(2^9)) (lo:=(15046483/2500000)) (hi:=(60185933/10000000)) 9 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt411 : (370225906606107410556797/62500000000000000000000:ℝ) ≤ actualSievePolynomialAt 411 ∧ actualSievePolynomialAt 411 ≤ (148091876118297261814125977/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (15046483/2500000:ℝ)) logAt411.1 logAt411.2 using 1 <;> norm_num
theorem errorThrough411 {u : ℝ} (h1 : 1≤u) (h2 : u≤411) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤258
  · exact errorThrough258 h1 ha
  have al : (258:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 258) al h2
  · have hm := (mass_scaled 258 _ massAt258).1
    have hp := polynomialAt411.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 411 _ massAt411).2
    have hp := polynomialAt258.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
