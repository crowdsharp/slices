import W12MinimaxRidgeNsr5Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr5Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr5Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr5Dag.IdentityToInequalityRiskTransferAdapter
