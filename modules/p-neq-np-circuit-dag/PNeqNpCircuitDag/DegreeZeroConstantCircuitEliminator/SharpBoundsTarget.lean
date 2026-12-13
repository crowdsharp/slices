import PNeqNpCircuitDag.Specs
import Mathlib.Algebra.Order.Floor.Semiring

open scoped Classical

namespace PNeqNpCircuitDag.DegreeZeroConstantCircuitEliminator


theorem k0_const_circuit_ok : PNeqNpCircuitDag.Specs.DegreeZeroConstantCircuitEliminatorSpec := by
  intro hsupport C _
  let m := Nat.ceil C
  let n := m + 4
  refine ⟨n, by omega, ?_⟩
  intro S op gin1 gin2 out_wire hsize hac
  rw [pow_zero, mul_one] at hsize
  have hSm : S ≤ m := by exact_mod_cast (hsize.trans (Nat.le_ceil C))
  have hn : 2 ≤ n - 1 := by omega
  have hprod : 2 * n ≤ n * (n - 1) := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left n hn
  exact hsupport n S op gin1 gin2 out_wire (by omega) (by omega) hac

end PNeqNpCircuitDag.DegreeZeroConstantCircuitEliminator
