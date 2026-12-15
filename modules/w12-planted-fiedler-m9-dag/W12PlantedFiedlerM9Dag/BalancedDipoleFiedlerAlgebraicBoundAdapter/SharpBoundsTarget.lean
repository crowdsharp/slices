import W12PlantedFiedlerM9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12PlantedFiedlerM9Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter


theorem dipole_fiedler_alg_ok : W12PlantedFiedlerM9Dag.Specs.BalancedDipoleFiedlerAlgebraicBoundAdapterSpec := by
  intro Qu Qv Su Sv A B C hbal hA hB hQA hQB hC
  have hSv : Sv = -Su := by linarith only [hbal]
  rw [hSv] at hQB hC
  nlinarith only [hA, hB, hQA, hQB, hC]

end W12PlantedFiedlerM9Dag.BalancedDipoleFiedlerAlgebraicBoundAdapter
