import MoserWormCoverDag.Specs
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace MoserWormCoverDag.RigidPlacementIsometryAdapter


theorem rigid_placement_isometry_ok : MoserWormCoverDag.Specs.RigidPlacementIsometryAdapterSpec := by
  intro θ tx ty p q
  simp [Specs.RigidPlacement, show (1 : Fin 2) ≠ 0 by decide]
  linear_combination (((p 0 - q 0) ^ 2) + ((p 1 - q 1) ^ 2)) *
    (Real.sin_sq_add_cos_sq θ)

end MoserWormCoverDag.RigidPlacementIsometryAdapter
