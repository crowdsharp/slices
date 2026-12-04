import Pass70ConstantBound
import TwinBrunSieve.TwinConstant

namespace TwinBrunSieve.Certificate70

theorem eulerConstant_eq_manuscript : eulerConstant = TwinBrunSieve.twinConstant := rfl

theorem manuscript_constant_bound : TwinBrunSieve.twinConstant ≤ (132032419387:ℝ)/100000000000 :=
  twinConstant_upper_180000

end TwinBrunSieve.Certificate70
