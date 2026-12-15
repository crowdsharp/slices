import W11CantelliTailT6Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CantelliTailT6Dag.CantelliSquareCancellationDivisionAdapter


theorem cantelli_sq_div_ok : W11CantelliTailT6Dag.Specs.CantelliSquareCancellationDivisionAdapterSpec := by
  intro P h
  linarith only [h]

end W11CantelliTailT6Dag.CantelliSquareCancellationDivisionAdapter
