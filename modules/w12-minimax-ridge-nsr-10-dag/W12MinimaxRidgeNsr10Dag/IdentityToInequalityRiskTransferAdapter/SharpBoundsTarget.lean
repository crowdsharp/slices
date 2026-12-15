import W12MinimaxRidgeNsr10Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr10Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr10Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr10Dag.IdentityToInequalityRiskTransferAdapter
