import Pass88Knot
import Pass88Witness
import Pass88Cell03

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors6 : List (List ℕ) := [[5],[]]
private theorem piece6 : blockSum massUnits (1+4) 2 = 6666666666666666 := by
  have ht := weightTally_sound factors6 (1+4) 0 6666666666666666 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors6.length=2 by decide +kernel] using ht
theorem block4to6 : blockSum massUnits (1+4) 2 = 6666666666666666 :=
  (blockSum_add massUnits (1+4) 0 2).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+4) 0 = 0) piece6)
theorem massAt6 : blockSum massUnits 1 6 = 16666666666666666 :=
  (blockSum_add massUnits 1 4 2).trans (congrArg₂ (·+·) massAt4 block4to6)
private theorem logAt6 : (8958797/5000000:ℝ) ≤ Real.log (6:ℝ) ∧ Real.log (6:ℝ) ≤ (3583519/2000000:ℝ) := by
  have h := rational_log_certificate (x:=6) (q:=6/(2^3)) (lo:=(8958797/5000000)) (hi:=(3583519/2000000)) 3 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt6 : (414330436421607904850957/250000000000000000000000:ℝ) ≤ actualSievePolynomialAt 6 ∧ actualSievePolynomialAt 6 ≤ (1657380441850985683057073/1000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (8958797/5000000:ℝ)) logAt6.1 logAt6.2 using 1 <;> norm_num
theorem errorThrough6 {u : ℝ} (h1 : 1≤u) (h2 : u≤6) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤4
  · exact errorThrough4 h1 ha
  have al : (4:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 4) al h2
  · have hm := (mass_scaled 4 _ massAt4).1
    have hp := polynomialAt6.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 6 _ massAt6).2
    have hp := polynomialAt4.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
