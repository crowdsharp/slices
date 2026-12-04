import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell23
import Pass88Piece24G000
import Pass88Piece24G001

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo51419 : blockSum massUnits 1 51419 = 135598798435844511 :=
  (blockSum_add massUnits 1 43227 8192).trans (congrArg₂ (·+·) massAt43227 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence43227to51419) (by decide)))
theorem massAt56000 : blockSum massUnits 1 56000 = 137196922021463731 :=
  (blockSum_add massUnits 1 51419 4581).trans (congrArg₂ (·+·) sumTo51419 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence51419to56000) (by decide)))
private theorem logAt56000 : (109331069/10000000:ℝ) ≤ Real.log (56000:ℝ) ∧ Real.log (56000:ℝ) ≤ (10933107/1000000:ℝ) := by
  have h := rational_log_certificate (x:=56000) (q:=56000/(2^16)) (lo:=(109331069/10000000)) (hi:=(10933107/1000000)) 16 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt56000 : (13719503403102691656907853/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 56000 ∧ actualSievePolynomialAt 56000 ≤ (3429891757873874545191257/250000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (109331069/10000000:ℝ)) logAt56000.1 logAt56000.2 using 1 <;> norm_num
theorem errorThrough56000 {u : ℝ} (h1 : 1≤u) (h2 : u≤56000) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤43227
  · exact errorThrough43227 h1 ha
  have al : (43227:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 43227) al h2
  · have hm := (mass_scaled 43227 _ massAt43227).1
    have hp := polynomialAt56000.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 56000 _ massAt56000).2
    have hp := polynomialAt43227.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
