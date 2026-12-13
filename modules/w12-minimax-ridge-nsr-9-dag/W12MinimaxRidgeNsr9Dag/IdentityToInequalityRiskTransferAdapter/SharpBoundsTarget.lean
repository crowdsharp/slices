import W12MinimaxRidgeNsr9Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr9Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr9Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr9Dag.IdentityToInequalityRiskTransferAdapter
