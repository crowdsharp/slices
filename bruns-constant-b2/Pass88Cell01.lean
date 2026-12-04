import Pass88Knot
import Pass88Witness
import Pass88Cell00

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors2 : List (List ℕ) := [[]]
private theorem piece2 : blockSum massUnits (1+1) 1 = 0 := by
  have ht := weightTally_sound factors2 (1+1) 0 0 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors2.length=1 by decide +kernel] using ht
theorem block1to2 : blockSum massUnits (1+1) 1 = 0 :=
  (blockSum_add massUnits (1+1) 0 1).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+1) 0 = 0) piece2)
theorem massAt2 : blockSum massUnits 1 2 = 10000000000000000 :=
  (blockSum_add massUnits 1 1 1).trans (congrArg₂ (·+·) massAt1 block1to2)
private theorem logAt2 : (6931471/10000000:ℝ) ≤ Real.log (2:ℝ) ∧ Real.log (2:ℝ) ≤ (433217/625000:ℝ) := by
  have h := rational_log_certificate (x:=2) (q:=2/(2^1)) (lo:=(6931471/10000000)) (hi:=(433217/625000)) 1 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt2 : (917719073553142120370693/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 2 ∧ actualSievePolynomialAt 2 ≤ (89626700587340364590777/97656250000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (6931471/10000000:ℝ)) logAt2.1 logAt2.2 using 1 <;> norm_num
theorem errorThrough2 {u : ℝ} (h1 : 1≤u) (h2 : u≤2) : |actualSieveError u| ≤ 944463/10^6 := by
  have al := h1
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 1) al h2
  · have hm := (mass_scaled 1 _ massAt1).1
    have hp := polynomialAt2.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 2 _ massAt2).2
    have hp := polynomialAt1.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
