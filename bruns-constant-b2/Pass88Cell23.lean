import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell22
import Pass88Piece23G000
import Pass88Piece23G001

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo35329 : blockSum massUnits 1 35329 = 128577175324249130 :=
  (blockSum_add massUnits 1 27137 8192).trans (congrArg₂ (·+·) massAt27137 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence27137to35329) (by decide)))
theorem massAt43227 : blockSum massUnits 1 43227 = 132332463468430058 :=
  (blockSum_add massUnits 1 35329 7898).trans (congrArg₂ (·+·) sumTo35329 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence35329to43227) (by decide)))
private theorem logAt43227 : (21348441/2000000:ℝ) ≤ Real.log (43227:ℝ) ∧ Real.log (43227:ℝ) ≤ (53371103/5000000:ℝ) := by
  have h := rational_log_certificate (x:=43227) (q:=43227/(2^15)) (lo:=(21348441/2000000)) (hi:=(53371103/5000000)) 15 16
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt43227 : (529310398390255956467413/40000000000000000000000:ℝ) ≤ actualSievePolynomialAt 43227 ∧ actualSievePolynomialAt 43227 ≤ (82705146250066015681985137/6250000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (21348441/2000000:ℝ)) logAt43227.1 logAt43227.2 using 1 <;> norm_num
theorem errorThrough43227 {u : ℝ} (h1 : 1≤u) (h2 : u≤43227) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤27137
  · exact errorThrough27137 h1 ha
  have al : (27137:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 27137) al h2
  · have hm := (mass_scaled 27137 _ massAt27137).1
    have hp := polynomialAt43227.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 43227 _ massAt43227).2
    have hp := polynomialAt27137.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
