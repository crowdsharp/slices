import W12MinimaxRidgeNsr2Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr2Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr2Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr2Dag.IdentityToInequalityRiskTransferAdapter
