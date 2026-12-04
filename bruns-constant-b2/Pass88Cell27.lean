import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell26
import Pass88Piece27G000
import Pass88Piece27G001
import Pass88Piece27G002
import Pass88Piece27G003
import Pass88Piece27G004
import Pass88Piece27G005

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo111620 : blockSum massUnits 1 111620 = 150585907603454640 :=
  (blockSum_add massUnits 1 103428 8192).trans (congrArg₂ (·+·) massAt103428 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence103428to111620) (by decide)))
private theorem sumTo119812 : blockSum massUnits 1 119812 = 151999733076578295 :=
  (blockSum_add massUnits 1 111620 8192).trans (congrArg₂ (·+·) sumTo111620 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence111620to119812) (by decide)))
private theorem sumTo128004 : blockSum massUnits 1 128004 = 153313134530366139 :=
  (blockSum_add massUnits 1 119812 8192).trans (congrArg₂ (·+·) sumTo119812 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence119812to128004) (by decide)))
private theorem sumTo136196 : blockSum massUnits 1 136196 = 154539577612254277 :=
  (blockSum_add massUnits 1 128004 8192).trans (congrArg₂ (·+·) sumTo128004 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence128004to136196) (by decide)))
private theorem sumTo144388 : blockSum massUnits 1 144388 = 155714958061774654 :=
  (blockSum_add massUnits 1 136196 8192).trans (congrArg₂ (·+·) sumTo136196 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence136196to144388) (by decide)))
theorem massAt150379 : blockSum massUnits 1 150379 = 156545714331962165 :=
  (blockSum_add massUnits 1 144388 5991).trans (congrArg₂ (·+·) sumTo144388 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence144388to150379) (by decide)))
private theorem logAt150379 : (5960457/500000:ℝ) ≤ Real.log (150379:ℝ) ∧ Real.log (150379:ℝ) ≤ (119209141/10000000:ℝ) := by
  have h := rational_log_certificate (x:=150379) (q:=150379/(2^17)) (lo:=(5960457/500000)) (hi:=(119209141/10000000)) 17 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt150379 : (39136121659818842312677/2500000000000000000000:ℝ) ≤ actualSievePolynomialAt 150379 ∧ actualSievePolynomialAt 150379 ≤ (391362825903306848954307433/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (5960457/500000:ℝ)) logAt150379.1 logAt150379.2 using 1 <;> norm_num
theorem errorThrough150379 {u : ℝ} (h1 : 1≤u) (h2 : u≤150379) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤103428
  · exact errorThrough103428 h1 ha
  have al : (103428:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 103428) al h2
  · have hm := (mass_scaled 103428 _ massAt103428).1
    have hp := polynomialAt150379.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 150379 _ massAt150379).2
    have hp := polynomialAt103428.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
