import AlonNullstellensatzDag.Specs

open scoped Classical

namespace AlonNullstellensatzDag.ReductionGate

theorem reduction_gate_ok : AlonNullstellensatzDag.Specs.ReductionGateSpec := by
  intro base univariate slice n
  induction n with
  | zero =>
    intro t P S _ hcoeff _
    exact base t P S hcoeff
  | succ n ih => exact slice n ih univariate

end AlonNullstellensatzDag.ReductionGate
