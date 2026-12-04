import Pass88Knot
import Pass88Witness
import Pass88Cell01

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors3 : List (List ℕ) := [[]]
private theorem piece3 : blockSum massUnits (1+2) 1 = 0 := by
  have ht := weightTally_sound factors3 (1+2) 0 0 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors3.length=1 by decide +kernel] using ht
theorem block2to3 : blockSum massUnits (1+2) 1 = 0 :=
  (blockSum_add massUnits (1+2) 0 1).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+2) 0 = 0) piece3)
theorem massAt3 : blockSum massUnits 1 3 = 10000000000000000 :=
  (blockSum_add massUnits 1 2 1).trans (congrArg₂ (·+·) massAt2 block2to3)
private theorem logAt3 : (5493061/5000000:ℝ) ≤ Real.log (3:ℝ) ∧ Real.log (3:ℝ) ≤ (10986123/10000000:ℝ) := by
  have h := rational_log_certificate (x:=3) (q:=3/(2^2)) (lo:=(5493061/5000000)) (hi:=(10986123/10000000)) 2 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt3 : (293236472273729469263933/250000000000000000000000:ℝ) ≤ actualSievePolynomialAt 3 ∧ actualSievePolynomialAt 3 ≤ (29325108872835768133035497/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (5493061/5000000:ℝ)) logAt3.1 logAt3.2 using 1 <;> norm_num
theorem errorThrough3 {u : ℝ} (h1 : 1≤u) (h2 : u≤3) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤2
  · exact errorThrough2 h1 ha
  have al : (2:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 2) al h2
  · have hm := (mass_scaled 2 _ massAt2).1
    have hp := polynomialAt3.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 3 _ massAt3).2
    have hp := polynomialAt2.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
