import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell29
import Pass88Piece30G000
import Pass88Piece30G001
import Pass88Piece30G002
import Pass88Piece30G003
import Pass88Piece30G004
import Pass88Piece30G005
import Pass88Piece30G006
import Pass88Piece30G007
import Pass88Piece30G008
import Pass88Piece30G009
import Pass88Piece30G010
import Pass88Piece30G011
import Pass88Piece30G012
import Pass88Piece30G013
import Pass88Piece30G014
import Pass88Piece30G015
import Pass88Piece30G016
import Pass88Piece30G017

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo326090 : blockSum massUnits 1 326090 = 172568293636805229 :=
  (blockSum_add massUnits 1 317898 8192).trans (congrArg₂ (·+·) massAt317898 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence317898to326090) (by decide)))
private theorem sumTo334282 : blockSum massUnits 1 334282 = 173092430082020109 :=
  (blockSum_add massUnits 1 326090 8192).trans (congrArg₂ (·+·) sumTo326090 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence326090to334282) (by decide)))
private theorem sumTo342474 : blockSum massUnits 1 342474 = 173607636435391236 :=
  (blockSum_add massUnits 1 334282 8192).trans (congrArg₂ (·+·) sumTo334282 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence334282to342474) (by decide)))
private theorem sumTo350666 : blockSum massUnits 1 350666 = 174112353258271134 :=
  (blockSum_add massUnits 1 342474 8192).trans (congrArg₂ (·+·) sumTo342474 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence342474to350666) (by decide)))
private theorem sumTo358858 : blockSum massUnits 1 358858 = 174602189764282364 :=
  (blockSum_add massUnits 1 350666 8192).trans (congrArg₂ (·+·) sumTo350666 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence350666to358858) (by decide)))
private theorem sumTo367050 : blockSum massUnits 1 367050 = 175086027499787367 :=
  (blockSum_add massUnits 1 358858 8192).trans (congrArg₂ (·+·) sumTo358858 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence358858to367050) (by decide)))
private theorem sumTo375242 : blockSum massUnits 1 375242 = 175551889483137319 :=
  (blockSum_add massUnits 1 367050 8192).trans (congrArg₂ (·+·) sumTo367050 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence367050to375242) (by decide)))
private theorem sumTo383434 : blockSum massUnits 1 383434 = 176006179627471580 :=
  (blockSum_add massUnits 1 375242 8192).trans (congrArg₂ (·+·) sumTo375242 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence375242to383434) (by decide)))
private theorem sumTo391626 : blockSum massUnits 1 391626 = 176466214115722838 :=
  (blockSum_add massUnits 1 383434 8192).trans (congrArg₂ (·+·) sumTo383434 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence383434to391626) (by decide)))
private theorem sumTo399818 : blockSum massUnits 1 399818 = 176913426129440917 :=
  (blockSum_add massUnits 1 391626 8192).trans (congrArg₂ (·+·) sumTo391626 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence391626to399818) (by decide)))
private theorem sumTo408010 : blockSum massUnits 1 408010 = 177345761040819698 :=
  (blockSum_add massUnits 1 399818 8192).trans (congrArg₂ (·+·) sumTo399818 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence399818to408010) (by decide)))
private theorem sumTo416202 : blockSum massUnits 1 416202 = 177774088965869995 :=
  (blockSum_add massUnits 1 408010 8192).trans (congrArg₂ (·+·) sumTo408010 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence408010to416202) (by decide)))
private theorem sumTo424394 : blockSum massUnits 1 424394 = 178191420854458347 :=
  (blockSum_add massUnits 1 416202 8192).trans (congrArg₂ (·+·) sumTo416202 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence416202to424394) (by decide)))
private theorem sumTo432586 : blockSum massUnits 1 432586 = 178602940942679686 :=
  (blockSum_add massUnits 1 424394 8192).trans (congrArg₂ (·+·) sumTo424394 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence424394to432586) (by decide)))
private theorem sumTo440778 : blockSum massUnits 1 440778 = 179004646052748920 :=
  (blockSum_add massUnits 1 432586 8192).trans (congrArg₂ (·+·) sumTo432586 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence432586to440778) (by decide)))
private theorem sumTo448970 : blockSum massUnits 1 448970 = 179402206706638572 :=
  (blockSum_add massUnits 1 440778 8192).trans (congrArg₂ (·+·) sumTo440778 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence440778to448970) (by decide)))
private theorem sumTo457162 : blockSum massUnits 1 457162 = 179793517753819246 :=
  (blockSum_add massUnits 1 448970 8192).trans (congrArg₂ (·+·) sumTo448970 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence448970to457162) (by decide)))
theorem massAt462209 : blockSum massUnits 1 462209 = 180031567230185663 :=
  (blockSum_add massUnits 1 457162 5047).trans (congrArg₂ (·+·) sumTo457162 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence457162to462209) (by decide)))
private theorem logAt462209 : (32609431/2500000:ℝ) ≤ Real.log (462209:ℝ) ∧ Real.log (462209:ℝ) ≤ (5217509/400000:ℝ) := by
  have h := rational_log_certificate (x:=462209) (q:=462209/(2^19)) (lo:=(32609431/2500000)) (hi:=(5217509/400000)) 19 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt462209 : (1125219969585967196110853/62500000000000000000000:ℝ) ≤ actualSievePolynomialAt 462209 ∧ actualSievePolynomialAt 462209 ≤ (720143391241001055977033/40000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (32609431/2500000:ℝ)) logAt462209.1 logAt462209.2 using 1 <;> norm_num
theorem errorThrough462209 {u : ℝ} (h1 : 1≤u) (h2 : u≤462209) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤317898
  · exact errorThrough317898 h1 ha
  have al : (317898:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 317898) al h2
  · have hm := (mass_scaled 317898 _ massAt317898).1
    have hp := polynomialAt462209.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 462209 _ massAt462209).2
    have hp := polynomialAt317898.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
