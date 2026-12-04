import Pass88Knot
import Pass88Witness
import Pass88Cell04

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors10 : List (List ℕ) := [[7],[],[],[]]
private theorem piece10 : blockSum massUnits (1+6) 4 = 4000000000000000 := by
  have ht := weightTally_sound factors10 (1+6) 0 4000000000000000 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors10.length=4 by decide +kernel] using ht
theorem block6to10 : blockSum massUnits (1+6) 4 = 4000000000000000 :=
  (blockSum_add massUnits (1+6) 0 4).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+6) 0 = 0) piece10)
theorem massAt10 : blockSum massUnits 1 10 = 20666666666666666 :=
  (blockSum_add massUnits 1 6 4).trans (congrArg₂ (·+·) massAt6 block6to10)
private theorem logAt10 : (460517/200000:ℝ) ≤ Real.log (10:ℝ) ∧ Real.log (10:ℝ) ≤ (23025851/10000000:ℝ) := by
  have h := rational_log_certificate (x:=10) (q:=10/(2^3)) (lo:=(460517/200000)) (hi:=(23025851/10000000)) 3 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt10 : (821243028140515740797/400000000000000000000:ℝ) ≤ actualSievePolynomialAt 10 ∧ actualSievePolynomialAt 10 ≤ (51329161230816050522365193/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (460517/200000:ℝ)) logAt10.1 logAt10.2 using 1 <;> norm_num
theorem errorThrough10 {u : ℝ} (h1 : 1≤u) (h2 : u≤10) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤6
  · exact errorThrough6 h1 ha
  have al : (6:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 6) al h2
  · have hm := (mass_scaled 6 _ massAt6).1
    have hp := polynomialAt10.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 10 _ massAt10).2
    have hp := polynomialAt6.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
