import SchwartzZippelPitDag.Specs

open scoped Classical

namespace SchwartzZippelPitDag.ReductionGate


theorem reduction_gate_ok : SchwartzZippelPitDag.Specs.ReductionGateSpec := by
  intro _ _ inductionWitness
  exact inductionWitness

end SchwartzZippelPitDag.ReductionGate
