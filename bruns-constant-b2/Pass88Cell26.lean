import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell25
import Pass88Piece26G000
import Pass88Piece26G001
import Pass88Piece26G002
import Pass88Piece26G003

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo79328 : blockSum massUnits 1 79328 = 143875150907928934 :=
  (blockSum_add massUnits 1 71136 8192).trans (congrArg₂ (·+·) massAt71136 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence71136to79328) (by decide)))
private theorem sumTo87520 : blockSum massUnits 1 87520 = 145777783910412722 :=
  (blockSum_add massUnits 1 79328 8192).trans (congrArg₂ (·+·) sumTo79328 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence79328to87520) (by decide)))
private theorem sumTo95712 : blockSum massUnits 1 95712 = 147550286356762178 :=
  (blockSum_add massUnits 1 87520 8192).trans (congrArg₂ (·+·) sumTo87520 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence87520to95712) (by decide)))
theorem massAt103428 : blockSum massUnits 1 103428 = 149075921488741548 :=
  (blockSum_add massUnits 1 95712 7716).trans (congrArg₂ (·+·) sumTo95712 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence95712to103428) (by decide)))
private theorem logAt103428 : (115466309/10000000:ℝ) ≤ Real.log (103428:ℝ) ∧ Real.log (103428:ℝ) ≤ (11546631/1000000:ℝ) := by
  have h := rational_log_certificate (x:=103428) (q:=103428/(2^17)) (lo:=(115466309/10000000)) (hi:=(11546631/1000000)) 17 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt103428 : (14906798653289643845136413/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 103428 ∧ actualSievePolynomialAt 103428 ≤ (3726715684705747666149473/250000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (115466309/10000000:ℝ)) logAt103428.1 logAt103428.2 using 1 <;> norm_num
theorem errorThrough103428 {u : ℝ} (h1 : 1≤u) (h2 : u≤103428) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤71136
  · exact errorThrough71136 h1 ha
  have al : (71136:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 71136) al h2
  · have hm := (mass_scaled 71136 _ massAt71136).1
    have hp := polynomialAt103428.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 103428 _ massAt103428).2
    have hp := polynomialAt71136.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
