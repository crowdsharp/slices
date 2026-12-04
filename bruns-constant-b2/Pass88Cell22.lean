import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell21
import Pass88Piece22G000
import Pass88Piece22G001

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo25228 : blockSum massUnits 1 25228 = 122475266145660984 :=
  (blockSum_add massUnits 1 17036 8192).trans (congrArg₂ (·+·) massAt17036 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence17036to25228) (by decide)))
theorem massAt27137 : blockSum massUnits 1 27137 = 123772553236058643 :=
  (blockSum_add massUnits 1 25228 1909).trans (congrArg₂ (·+·) sumTo25228 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence25228to27137) (by decide)))
private theorem logAt27137 : (102086533/10000000:ℝ) ≤ Real.log (27137:ℝ) ∧ Real.log (27137:ℝ) ≤ (51043267/5000000:ℝ) := by
  have h := rational_log_certificate (x:=27137) (q:=27137/(2^15)) (lo:=(102086533/10000000)) (hi:=(51043267/5000000)) 15 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt27137 : (12378714889931425265175197/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 27137 ∧ actualSievePolynomialAt 27137 ≤ (77367362493465651885336377/6250000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (102086533/10000000:ℝ)) logAt27137.1 logAt27137.2 using 1 <;> norm_num
theorem errorThrough27137 {u : ℝ} (h1 : 1≤u) (h2 : u≤27137) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤17036
  · exact errorThrough17036 h1 ha
  have al : (17036:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 17036) al h2
  · have hm := (mass_scaled 17036 _ massAt17036).1
    have hp := polynomialAt27137.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 27137 _ massAt27137).2
    have hp := polynomialAt17036.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
