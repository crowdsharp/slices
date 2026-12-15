import W12RockafellarProxK3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12RockafellarProxK3Dag.ResolventSquaredFactorDivisionAdapter


theorem resolvent_div_ok : W12RockafellarProxK3Dag.Specs.ResolventSquaredFactorDivisionAdapterSpec := by
  intro S₁ S₂ h
  linarith only [h]

end W12RockafellarProxK3Dag.ResolventSquaredFactorDivisionAdapter
