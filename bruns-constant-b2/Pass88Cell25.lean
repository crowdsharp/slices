import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell24
import Pass88Piece25G000
import Pass88Piece25G001

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo64192 : blockSum massUnits 1 64192 = 139797406826240017 :=
  (blockSum_add massUnits 1 56000 8192).trans (congrArg₂ (·+·) massAt56000 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence56000to64192) (by decide)))
theorem massAt71136 : blockSum massUnits 1 71136 = 141772395170109628 :=
  (blockSum_add massUnits 1 64192 6944).trans (congrArg₂ (·+·) sumTo64192 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence64192to71136) (by decide)))
private theorem logAt71136 : (3491359/312500:ℝ) ≤ Real.log (71136:ℝ) ∧ Real.log (71136:ℝ) ≤ (111723489/10000000:ℝ) := by
  have h := rational_log_certificate (x:=71136) (q:=71136/(2^16)) (lo:=(3491359/312500)) (hi:=(111723489/10000000)) 16 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt71136 : (13844564542808191725863/976562500000000000000:ℝ) ≤ actualSievePolynomialAt 71136 ∧ actualSievePolynomialAt 71136 ≤ (354422447415053726956184753/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (3491359/312500:ℝ)) logAt71136.1 logAt71136.2 using 1 <;> norm_num
theorem errorThrough71136 {u : ℝ} (h1 : 1≤u) (h2 : u≤71136) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤56000
  · exact errorThrough56000 h1 ha
  have al : (56000:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 56000) al h2
  · have hm := (mass_scaled 56000 _ massAt56000).1
    have hp := polynomialAt71136.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 71136 _ massAt71136).2
    have hp := polynomialAt56000.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
