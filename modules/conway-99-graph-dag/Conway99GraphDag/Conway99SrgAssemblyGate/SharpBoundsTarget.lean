import Conway99GraphDag.Specs

open scoped Classical

namespace Conway99GraphDag.Conway99SrgAssemblyGate


theorem conway99_srg_gate_ok : Conway99GraphDag.Specs.Conway99SrgAssemblyGateSpec := by
  intro _ _ _ h
  exact h

end Conway99GraphDag.Conway99SrgAssemblyGate
