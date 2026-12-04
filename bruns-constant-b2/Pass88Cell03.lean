import Pass88Knot
import Pass88Witness
import Pass88Cell02

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors4 : List (List ℕ) := [[]]
private theorem piece4 : blockSum massUnits (1+3) 1 = 0 := by
  have ht := weightTally_sound factors4 (1+3) 0 0 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors4.length=1 by decide +kernel] using ht
theorem block3to4 : blockSum massUnits (1+3) 1 = 0 :=
  (blockSum_add massUnits (1+3) 0 1).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+3) 0 = 0) piece4)
theorem massAt4 : blockSum massUnits 1 4 = 10000000000000000 :=
  (blockSum_add massUnits 1 3 1).trans (congrArg₂ (·+·) massAt3 block3to4)
private theorem logAt4 : (13862943/10000000:ℝ) ≤ Real.log (4:ℝ) ∧ Real.log (4:ℝ) ≤ (433217/312500:ℝ) := by
  have h := rational_log_certificate (x:=4) (q:=4/(2^2)) (lo:=(13862943/10000000)) (hi:=(433217/312500)) 2 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt4 : (1366617896849533589067877/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 4 ∧ actualSievePolynomialAt 4 ≤ (33366124409481281778277/24414062500000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (13862943/10000000:ℝ)) logAt4.1 logAt4.2 using 1 <;> norm_num
theorem errorThrough4 {u : ℝ} (h1 : 1≤u) (h2 : u≤4) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤3
  · exact errorThrough3 h1 ha
  have al : (3:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 3) al h2
  · have hm := (mass_scaled 3 _ massAt3).1
    have hp := polynomialAt4.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 4 _ massAt4).2
    have hp := polynomialAt3.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
