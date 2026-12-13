import HadamardDet23Dag.Specs

namespace HadamardDet23Dag.NormalizedUpperBoundHadamard23Gate

theorem norm_upper_hadamard23_gate_ok : Specs.NormalizedUpperBoundHadamard23GateSpec := by
  intro _ achievable normalize normalizedBound
  exact ⟨normalize normalizedBound, achievable⟩

#print axioms norm_upper_hadamard23_gate_ok
end HadamardDet23Dag.NormalizedUpperBoundHadamard23Gate
