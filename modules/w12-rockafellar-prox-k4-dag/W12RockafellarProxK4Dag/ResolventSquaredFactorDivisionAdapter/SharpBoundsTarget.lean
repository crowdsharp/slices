import W12RockafellarProxK4Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12RockafellarProxK4Dag.ResolventSquaredFactorDivisionAdapter


theorem resolvent_div_ok : W12RockafellarProxK4Dag.Specs.ResolventSquaredFactorDivisionAdapterSpec := by
  intro S₁ S₂ h
  linarith only [h]

end W12RockafellarProxK4Dag.ResolventSquaredFactorDivisionAdapter
