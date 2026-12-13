import W12WardropPoaBeta9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12WardropPoaBeta9Dag.WardropPoaRatioDivisionAdapter


theorem wardrop_poa_div_ok : W12WardropPoaBeta9Dag.Specs.WardropPoaRatioDivisionAdapterSpec := by
  intro Cx Cy h
  linarith only [h]

end W12WardropPoaBeta9Dag.WardropPoaRatioDivisionAdapter
