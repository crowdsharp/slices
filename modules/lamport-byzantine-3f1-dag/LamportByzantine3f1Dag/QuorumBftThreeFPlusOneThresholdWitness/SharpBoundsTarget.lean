import LamportByzantine3f1Dag.Specs

namespace LamportByzantine3f1Dag.QuorumBftThreeFPlusOneThresholdWitness

theorem quorum_bft_3f1_ok : Specs.QuorumBftThreeFPlusOneThresholdWitnessSpec := by
  intro n f _
  constructor
  · rintro ⟨Q, hQ, h⟩
    omega
  · intro h
    exact ⟨n - f, le_rfl, by omega⟩

#print axioms quorum_bft_3f1_ok
end LamportByzantine3f1Dag.QuorumBftThreeFPlusOneThresholdWitness
