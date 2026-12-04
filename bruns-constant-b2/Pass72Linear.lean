import Pass72Eta
import Pass72Coefficients

namespace TwinBrunSieve.Certificate72

noncomputable abbrev linearCoefficient :=
  2*Real.eulerMascheroniConstant*kernelMoment 0-kernelMoment 1

theorem linear_coefficient_enclosure :
    (51637681026:ℝ)/10^11 ≤ linearCoefficient ∧ linearCoefficient ≤ (51637939560:ℝ)/10^11 := by
  have eq : linearCoefficient = etaRatio*(kernelMoment 0/2) :=
    (div_eq_iff laurent_leading_coefficient_pos.ne').mp rfl
  rw [eq]
  obtain ⟨el,eu⟩ := eta_ratio_enclosure
  obtain ⟨al,au⟩ := leading_coefficient_enclosure
  have en : 0 ≤ etaRatio := le_trans (by norm_num) el
  constructor
  · exact (by norm_num : (51637681026:ℝ)/10^11 ≤ (818141755/10^8)*(6311581179/10^11)).trans
      (mul_le_mul el al (by norm_num) en)
  · exact (mul_le_mul eu au laurent_leading_coefficient_pos.le (by norm_num)).trans
      (by norm_num : (818145023/10^8:ℝ)*(6311587568/10^11) ≤ 51637939560/10^11)

end TwinBrunSieve.Certificate72

