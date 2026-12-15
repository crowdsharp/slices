import PolyaBurnsideDag.Specs
namespace PolyaBurnsideDag.ReductionGate
open PolyaBurnsideDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro grouping fixedPoints divides n k hn
  rw [← grouping n k hn]
  simpa only [fun r => fixedPoints n k r hn] using divides n k hn
#print axioms reduction_gate_ok
end PolyaBurnsideDag.ReductionGate
