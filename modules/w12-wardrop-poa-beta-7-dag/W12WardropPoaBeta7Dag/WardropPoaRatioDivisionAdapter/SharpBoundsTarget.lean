import W12WardropPoaBeta7Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12WardropPoaBeta7Dag.WardropPoaRatioDivisionAdapter


theorem wardrop_poa_div_ok : W12WardropPoaBeta7Dag.Specs.WardropPoaRatioDivisionAdapterSpec := by
  intro Cx Cy h
  linarith only [h]

end W12WardropPoaBeta7Dag.WardropPoaRatioDivisionAdapter
