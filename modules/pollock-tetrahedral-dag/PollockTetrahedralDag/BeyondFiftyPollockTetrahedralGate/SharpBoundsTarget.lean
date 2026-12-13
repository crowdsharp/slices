import PollockTetrahedralDag.Specs

open scoped Classical

namespace PollockTetrahedralDag.BeyondFiftyPollockTetrahedralGate


theorem n51_plus_pollock_gate_ok : PollockTetrahedralDag.Specs.BeyondFiftyPollockTetrahedralGateSpec := by
  intro hsmall hlarge n
  by_cases hn : n ≤ 50
  · exact hsmall n hn
  · exact hlarge n (by omega)

end PollockTetrahedralDag.BeyondFiftyPollockTetrahedralGate
