import W12RockafellarProxK1Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12RockafellarProxK1Dag.ResolventSquaredFactorDivisionAdapter


theorem resolvent_div_ok : W12RockafellarProxK1Dag.Specs.ResolventSquaredFactorDivisionAdapterSpec := by
  intro S₁ S₂ h
  linarith only [h]

end W12RockafellarProxK1Dag.ResolventSquaredFactorDivisionAdapter
