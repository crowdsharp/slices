import Pass70FiniteBound
import Pass70Euler

namespace TwinBrunSieve.Certificate70

theorem twinConstant_upper_180000 : eulerConstant ≤ (132032419387:ℝ)/100000000000 := by
  linarith only [(finite_prefix_enclosure (N:=180000) (by decide)).2, prefix_bound_180000]

end TwinBrunSieve.Certificate70
