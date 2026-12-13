import Tutte5flowDag.Specs

open scoped Classical

namespace Tutte5flowDag.BalancedOrientationUnitFlowEliminator


theorem balanced_orientation_5flow_ok : Tutte5flowDag.Specs.BalancedOrientationUnitFlowEliminatorSpec := by
  intro n m u v hdeg
  refine ⟨fun _ => (1 : ℤ), fun _ => (by decide : (1 : ℤ) ≠ 0 ∧ |(1 : ℤ)| < 5), ?_⟩
  intro x
  simpa using congrArg (fun k : ℕ => (k : ℤ)) (hdeg x)

end Tutte5flowDag.BalancedOrientationUnitFlowEliminator
