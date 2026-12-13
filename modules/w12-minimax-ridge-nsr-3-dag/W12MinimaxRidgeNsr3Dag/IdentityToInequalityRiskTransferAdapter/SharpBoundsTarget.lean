import W12MinimaxRidgeNsr3Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr3Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr3Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr3Dag.IdentityToInequalityRiskTransferAdapter
