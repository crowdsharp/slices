import LamportByzantine3f1Dag.Specs

namespace LamportByzantine3f1Dag.ExplicitMaxQuorumArithmeticAdapter

theorem explicit_quorum_arith_ok : Specs.ExplicitMaxQuorumArithmeticAdapterSpec := by
  intro n f h
  omega

#print axioms explicit_quorum_arith_ok
end LamportByzantine3f1Dag.ExplicitMaxQuorumArithmeticAdapter
