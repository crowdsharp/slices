import W11CantelliTailT9Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CantelliTailT9Dag.CantelliSquareCancellationDivisionAdapter


theorem cantelli_sq_div_ok : W11CantelliTailT9Dag.Specs.CantelliSquareCancellationDivisionAdapterSpec := by
  intro P h
  linarith only [h]

end W11CantelliTailT9Dag.CantelliSquareCancellationDivisionAdapter
