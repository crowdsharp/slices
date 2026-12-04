import Pass69Global

namespace TwinBrunSieve.Certificate69
open Certificate53 Certificate68
open scoped BigOperators

/-- The main term before any analytic lower estimate for the reciprocal-cost sum. -/
noncomputable def intervalSieveBound (Q y : ℝ) : ℝ :=
  1 / fiveRoughCostSum Q (fun q => y/6 + (8988/10000)/fareyRadiusStar Q q)

end TwinBrunSieve.Certificate69
