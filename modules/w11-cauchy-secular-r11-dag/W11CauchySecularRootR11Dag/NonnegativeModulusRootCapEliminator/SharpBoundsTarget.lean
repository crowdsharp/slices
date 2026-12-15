import W11CauchySecularRootR11Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CauchySecularRootR11Dag.NonnegativeModulusRootCapEliminator


theorem nonneg_root_cap_ok : W11CauchySecularRootR11Dag.Specs.NonnegativeModulusRootCapEliminatorSpec := by
  intro r hr hprod
  exact le_of_not_gt fun h => hprod.not_gt (mul_pos (sub_pos.mpr h) (by linarith))

end W11CauchySecularRootR11Dag.NonnegativeModulusRootCapEliminator
