import SzemerediTrotterDag.Specs
import SzemerediTrotterDag.LinePairIntersectionAdapter
import SzemerediTrotterDag.CrossingNumberBridgeWitness
import SzemerediTrotterDag.HighDegreeLineSplitAdapter
import SzemerediTrotterDag.ReductionGate

namespace SzemerediTrotterDag.ApexClosure

theorem assembled : Specs.ApexTargetSpec :=
  ReductionGate.reduction_gate_ok
    LinePairIntersectionAdapter.line_pair_intersection_ok
    CrossingNumberBridgeWitness.crossing_number_bridge_ok
    HighDegreeLineSplitAdapter.high_degree_line_split_ok

-- The crossing witness already publishes the required qualified export.
example : SharpBounds.target_conjecture ↔ Specs.ApexTargetSpec := Iff.rfl

example : SharpBounds.target_conjecture := SharpBounds.target_theorem

end SzemerediTrotterDag.ApexClosure
