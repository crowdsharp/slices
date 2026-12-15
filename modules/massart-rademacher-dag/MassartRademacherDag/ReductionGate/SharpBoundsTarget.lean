import MassartRademacherDag.Specs

open scoped Classical

namespace MassartRademacherDag.ReductionGate


theorem reduction_gate_ok : MassartRademacherDag.Specs.ReductionGateSpec := by
  intro zero positive N m R v choice hN hR hnorm
  rcases hR.eq_or_lt with he | hp
  · subst R
    simpa using zero N m v choice hN (by simpa using hnorm)
  · exact positive N m R v choice hN hp hnorm

end MassartRademacherDag.ReductionGate
