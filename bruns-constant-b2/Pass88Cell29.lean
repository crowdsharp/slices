import Pass90CoreBridge
import Pass90LightBridge
import Pass88Knot
import Pass88Witness
import Pass88Cell28
import Pass88Piece29G000
import Pass88Piece29G001
import Pass88Piece29G002
import Pass88Piece29G003
import Pass88Piece29G004
import Pass88Piece29G005
import Pass88Piece29G006
import Pass88Piece29G007
import Pass88Piece29G008
import Pass88Piece29G009
import Pass88Piece29G010
import Pass88Piece29G011
import Pass88Piece29G012

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
attribute [local irreducible] blockSum massUnits
private theorem sumTo226836 : blockSum massUnits 1 226836 = 164955720562441646 :=
  (blockSum_add massUnits 1 218644 8192).trans (congrArg₂ (·+·) massAt218644 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence218644to226836) (by decide)))
private theorem sumTo235028 : blockSum massUnits 1 235028 = 165694785981072651 :=
  (blockSum_add massUnits 1 226836 8192).trans (congrArg₂ (·+·) sumTo226836 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence226836to235028) (by decide)))
private theorem sumTo243220 : blockSum massUnits 1 243220 = 166406581771901214 :=
  (blockSum_add massUnits 1 235028 8192).trans (congrArg₂ (·+·) sumTo235028 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence235028to243220) (by decide)))
private theorem sumTo251412 : blockSum massUnits 1 251412 = 167097512663830972 :=
  (blockSum_add massUnits 1 243220 8192).trans (congrArg₂ (·+·) sumTo243220 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence243220to251412) (by decide)))
private theorem sumTo259604 : blockSum massUnits 1 259604 = 167767126217781766 :=
  (blockSum_add massUnits 1 251412 8192).trans (congrArg₂ (·+·) sumTo251412 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence251412to259604) (by decide)))
private theorem sumTo267796 : blockSum massUnits 1 267796 = 168417615604417838 :=
  (blockSum_add massUnits 1 259604 8192).trans (congrArg₂ (·+·) sumTo259604 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence259604to267796) (by decide)))
private theorem sumTo275988 : blockSum massUnits 1 275988 = 169049472581723869 :=
  (blockSum_add massUnits 1 267796 8192).trans (congrArg₂ (·+·) sumTo267796 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence267796to275988) (by decide)))
private theorem sumTo284180 : blockSum massUnits 1 284180 = 169663611280018826 :=
  (blockSum_add massUnits 1 275988 8192).trans (congrArg₂ (·+·) sumTo275988 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence275988to284180) (by decide)))
private theorem sumTo292372 : blockSum massUnits 1 292372 = 170258923596595685 :=
  (blockSum_add massUnits 1 284180 8192).trans (congrArg₂ (·+·) sumTo284180 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence284180to292372) (by decide)))
private theorem sumTo300564 : blockSum massUnits 1 300564 = 170843415761094307 :=
  (blockSum_add massUnits 1 292372 8192).trans (congrArg₂ (·+·) sumTo292372 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence292372to300564) (by decide)))
private theorem sumTo308756 : blockSum massUnits 1 308756 = 171414003644920971 :=
  (blockSum_add massUnits 1 300564 8192).trans (congrArg₂ (·+·) sumTo300564 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence300564to308756) (by decide)))
private theorem sumTo316948 : blockSum massUnits 1 316948 = 171965083408309375 :=
  (blockSum_add massUnits 1 308756 8192).trans (congrArg₂ (·+·) sumTo308756 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence308756to316948) (by decide)))
theorem massAt317898 : blockSum massUnits 1 317898 = 172031661379316827 :=
  (blockSum_add massUnits 1 316948 950).trans (congrArg₂ (·+·) sumTo316948 (Certificate90.checked_mass_evidence (Certificate90Light.core_evidence Certificate90Core.massEvidence316948to317898) (by decide)))
private theorem logAt317898 : (63347429/5000000:ℝ) ≤ Real.log (317898:ℝ) ∧ Real.log (317898:ℝ) ≤ (126694859/10000000:ℝ) := by
  have h := rational_log_certificate (x:=317898) (q:=317898/(2^18)) (lo:=(63347429/5000000)) (hi:=(126694859/10000000)) 18 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt317898 : (4300702775112572112423293/250000000000000000000000:ℝ) ≤ actualSievePolynomialAt 317898 ∧ actualSievePolynomialAt 317898 ≤ (430071901592847538912003433/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (63347429/5000000:ℝ)) logAt317898.1 logAt317898.2 using 1 <;> norm_num
theorem errorThrough317898 {u : ℝ} (h1 : 1≤u) (h2 : u≤317898) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤218644
  · exact errorThrough218644 h1 ha
  have al : (218644:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 218644) al h2
  · have hm := (mass_scaled 218644 _ massAt218644).1
    have hp := polynomialAt317898.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 317898 _ massAt317898).2
    have hp := polynomialAt218644.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
