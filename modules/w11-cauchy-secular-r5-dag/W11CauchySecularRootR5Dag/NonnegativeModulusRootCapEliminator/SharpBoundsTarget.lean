import W11CauchySecularRootR5Dag.Specs
import Mathlib.Tactic.Linarith

namespace W11CauchySecularRootR5Dag.NonnegativeModulusRootCapEliminator

open Specs

theorem nonneg_root_cap_ok : NonnegativeModulusRootCapEliminatorSpec := by
  intro r hr h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h (by linarith only [hr] : 0 < r + 1))

#print axioms nonneg_root_cap_ok

end W11CauchySecularRootR5Dag.NonnegativeModulusRootCapEliminator
