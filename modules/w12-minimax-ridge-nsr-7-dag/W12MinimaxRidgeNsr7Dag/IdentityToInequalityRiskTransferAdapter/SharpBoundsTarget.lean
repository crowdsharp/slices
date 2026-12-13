import W12MinimaxRidgeNsr7Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr7Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr7Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr7Dag.IdentityToInequalityRiskTransferAdapter
