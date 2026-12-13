import W12MinimaxRidgeNsr4Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr4Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr4Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr4Dag.IdentityToInequalityRiskTransferAdapter
