import W12BhatiaDavisMu2Dag.Specs

namespace W12BhatiaDavisMu2Dag.ReductionGate

theorem reduction_gate_ok : W12BhatiaDavisMu2Dag.Specs.ReductionGateSpec := by
  intro hchord hsum hsub n w x hinterval hmass hmean
  apply hsub _ _ _ hmass hmean
  exact hsum n w x (fun i => (hinterval i).1)
    (fun i => hchord (x i) (hinterval i).2.1 (hinterval i).2.2)

#print axioms reduction_gate_ok

end W12BhatiaDavisMu2Dag.ReductionGate
