import W11CantelliTailT1Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CantelliTailT1Dag.CantelliSquareCancellationDivisionAdapter


theorem cantelli_sq_div_ok : W11CantelliTailT1Dag.Specs.CantelliSquareCancellationDivisionAdapterSpec := by
  intro P h
  linarith only [h]

end W11CantelliTailT1Dag.CantelliSquareCancellationDivisionAdapter
