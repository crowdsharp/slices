import W11CantelliTailT3Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11CantelliTailT3Dag.CantelliSquareCancellationDivisionAdapter


theorem cantelli_sq_div_ok : W11CantelliTailT3Dag.Specs.CantelliSquareCancellationDivisionAdapterSpec := by
  intro P h
  linarith only [h]

end W11CantelliTailT3Dag.CantelliSquareCancellationDivisionAdapter
