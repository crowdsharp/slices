import Pass74Eta
import Pass73Bounds
import Pass72Linear
import Pass72Constant

namespace TwinBrunSieve.Certificate74
open BrunTitchmarsh

theorem linear_coefficient_enclosure :
    (51637840299:ℝ)/10^11 ≤ Certificate72.linearCoefficient ∧
    Certificate72.linearCoefficient ≤ (51637866178:ℝ)/10^11 := by
  have eq : Certificate72.linearCoefficient = Certificate72.etaRatio*(kernelMoment 0/2) :=
    (div_eq_iff laurent_leading_coefficient_pos.ne').mp rfl
  rw [eq]
  have he := Certificate73.eta_ratio_enclosure.1.le
  have en : 0 ≤ Certificate72.etaRatio := le_trans (by norm_num) he
  constructor
  · exact (by norm_num : (51637840299:ℝ)/10^11 ≤ (81814394783/10^10)*(631158373/10^10)).trans
      (mul_le_mul he Certificate73.leading_lower (by norm_num) en)
  · exact (mul_le_mul eta_ratio_upper.le Certificate73.leading_upper
      laurent_leading_coefficient_pos.le (by norm_num)).trans
      (by norm_num : (8181440847/10^9:ℝ)*(63115858372/10^12) ≤ 51637866178/10^11)

theorem constant_coefficient_enclosure :
    (52946869381:ℝ)/10^11 ≤ Certificate72.constantCoefficient ∧
    Certificate72.constantCoefficient ≤ (52952678438:ℝ)/10^11 := by
  let g := Real.eulerMascheroniConstant
  let v := manuscriptS1+2*g
  let t := firstStieltjesConstant
  have hr := laurent_constant_coefficient_ratio g t
  change Certificate72.constantCoefficient/(kernelMoment 0/2) = v^2+manuscriptS2-2*g^2-4*t at hr
  have H := (div_eq_iff laurent_leading_coefficient_pos.ne').mp hr
  have vl := Certificate73.eta_ratio_enclosure.1
  have vu := eta_ratio_upper
  rw [Certificate72.etaRatio,laurent_linear_coefficient_ratio] at vl vu
  have lv : (81814394783:ℝ)/(2*10^10) ≤ v := by dsimp [v,g]; linarith only [vl]
  have uv : v ≤ (8181440847:ℝ)/(2*10^9) := by dsimp [v,g]; linarith only [vu]
  obtain ⟨gl,gu⟩ := euler_gamma_bounds47
  have v2l := pow_le_pow_left₀ (by norm_num) lv 2
  have v2u := pow_le_pow_left₀ (le_trans (by norm_num) lv) uv 2
  have g2l := pow_le_pow_left₀ (by norm_num) gl.le 2
  have g2u := pow_le_pow_left₀ (le_trans (by norm_num) gl.le) gu.le 2
  change _ ≤ g^2 at g2l
  change g^2 ≤ _ at g2u
  obtain ⟨_,_,cl,cu⟩ := Certificate72.prime_moment_enclosures
  obtain ⟨tl,tu⟩ := firstStieltjesConstant_numeric
  change _ ≤ t at tl
  change t ≤ _ at tu
  have lo : (838884052665:ℝ)/10^11 ≤ v^2+manuscriptS2-2*g^2-4*t := by
    linarith only [v2l,cl,g2u,tu]
  have hi : v^2+manuscriptS2-2*g^2-4*t ≤ (838975810563:ℝ)/10^11 := by
    linarith only [v2u,cu,g2l,tl]
  rw [H]
  constructor
  · exact (by norm_num : (52946869381:ℝ)/10^11 ≤ (838884052665/10^11)*(631158373/10^10)).trans
      (mul_le_mul lo Certificate73.leading_lower (by norm_num) (le_trans (by norm_num) lo))
  · exact (mul_le_mul hi Certificate73.leading_upper laurent_leading_coefficient_pos.le (by norm_num)).trans
      (by norm_num : (838975810563/10^11:ℝ)*(63115858372/10^12) ≤ 52952678438/10^11)
end TwinBrunSieve.Certificate74
