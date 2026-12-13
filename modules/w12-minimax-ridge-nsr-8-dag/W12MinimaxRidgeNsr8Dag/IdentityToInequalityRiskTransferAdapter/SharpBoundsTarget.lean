import W12MinimaxRidgeNsr8Dag.Specs

open scoped Classical

namespace W12MinimaxRidgeNsr8Dag.IdentityToInequalityRiskTransferAdapter


theorem risk_transfer_ok : W12MinimaxRidgeNsr8Dag.Specs.IdentityToInequalityRiskTransferAdapterSpec := by
  intro R E he h
  exact he.symm ▸ h

end W12MinimaxRidgeNsr8Dag.IdentityToInequalityRiskTransferAdapter
