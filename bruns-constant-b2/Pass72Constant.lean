import Pass72Laurent
import TwinBrunSieve.StieltjesNumericCertificate

namespace TwinBrunSieve.Certificate72

noncomputable abbrev constantCoefficient := laurentConstantAt firstStieltjesConstant

theorem constant_coefficient_enclosure :
    (52946280/10^8:ℝ) ≤ constantCoefficient ∧ constantCoefficient ≤ 52952938/10^8 :=
  constant_from_stieltjes_bounds firstStieltjesConstant_numeric.1 firstStieltjesConstant_numeric.2

end TwinBrunSieve.Certificate72

