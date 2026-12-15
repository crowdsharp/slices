import W12RockafellarProxK2Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12RockafellarProxK2Dag.ResolventSquaredFactorDivisionAdapter


theorem resolvent_div_ok : W12RockafellarProxK2Dag.Specs.ResolventSquaredFactorDivisionAdapterSpec := by
  intro S₁ S₂ h
  linarith only [h]

end W12RockafellarProxK2Dag.ResolventSquaredFactorDivisionAdapter
