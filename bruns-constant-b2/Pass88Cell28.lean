import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell27
import Pass88Piece28G000
import Pass88Piece28G001
import Pass88Piece28G002
import Pass88Piece28G003
import Pass88Piece28G004
import Pass88Piece28G005
import Pass88Piece28G006
import Pass88Piece28G007
import Pass88Piece28G008

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo158571 : blockSum massUnits 1 158571 = 157616764148353777 :=
  (blockSum_add massUnits 1 150379 8192).trans (congrArg₂ (·+·) massAt150379 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence150379to158571) (by decide)))
private theorem sumTo166763 : blockSum massUnits 1 166763 = 158641381721919922 :=
  (blockSum_add massUnits 1 158571 8192).trans (congrArg₂ (·+·) sumTo158571 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence158571to166763) (by decide)))
private theorem sumTo174955 : blockSum massUnits 1 174955 = 159621413556914544 :=
  (blockSum_add massUnits 1 166763 8192).trans (congrArg₂ (·+·) sumTo166763 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence166763to174955) (by decide)))
private theorem sumTo183147 : blockSum massUnits 1 183147 = 160554024658400567 :=
  (blockSum_add massUnits 1 174955 8192).trans (congrArg₂ (·+·) sumTo174955 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence174955to183147) (by decide)))
private theorem sumTo191339 : blockSum massUnits 1 191339 = 161453523872973600 :=
  (blockSum_add massUnits 1 183147 8192).trans (congrArg₂ (·+·) sumTo183147 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence183147to191339) (by decide)))
private theorem sumTo199531 : blockSum massUnits 1 199531 = 162303854549797174 :=
  (blockSum_add massUnits 1 191339 8192).trans (congrArg₂ (·+·) sumTo191339 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence191339to199531) (by decide)))
private theorem sumTo207723 : blockSum massUnits 1 207723 = 163135885359742150 :=
  (blockSum_add massUnits 1 199531 8192).trans (congrArg₂ (·+·) sumTo199531 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence199531to207723) (by decide)))
private theorem sumTo215915 : blockSum massUnits 1 215915 = 163933343312225670 :=
  (blockSum_add massUnits 1 207723 8192).trans (congrArg₂ (·+·) sumTo207723 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence207723to215915) (by decide)))
theorem massAt218644 : blockSum massUnits 1 218644 = 164189334426323661 :=
  (blockSum_add massUnits 1 215915 2729).trans (congrArg₂ (·+·) sumTo215915 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence215915to218644) (by decide)))
private theorem logAt218644 : (122952001/10000000:ℝ) ≤ Real.log (218644:ℝ) ∧ Real.log (218644:ℝ) ≤ (61476001/5000000:ℝ) := by
  have h := rational_log_certificate (x:=218644) (q:=218644/(2^18)) (lo:=(122952001/10000000)) (hi:=(61476001/5000000)) 18 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt218644 : (16419788402332364876350373/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 218644 ∧ actualSievePolynomialAt 218644 ≤ (102624081669467017210500593/6250000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (122952001/10000000:ℝ)) logAt218644.1 logAt218644.2 using 1 <;> norm_num
theorem errorThrough218644 {u : ℝ} (h1 : 1≤u) (h2 : u≤218644) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤150379
  · exact errorThrough150379 h1 ha
  have al : (150379:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 150379) al h2
  · have hm := (mass_scaled 150379 _ massAt150379).1
    have hp := polynomialAt218644.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 218644 _ massAt218644).2
    have hp := polynomialAt150379.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
