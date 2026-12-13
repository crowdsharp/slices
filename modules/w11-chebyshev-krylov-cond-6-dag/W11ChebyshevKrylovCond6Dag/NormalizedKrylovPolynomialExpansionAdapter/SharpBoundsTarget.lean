import W11ChebyshevKrylovCond6Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11ChebyshevKrylovCond6Dag.NormalizedKrylovPolynomialExpansionAdapter


theorem krylov_poly_id_ok : W11ChebyshevKrylovCond6Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring

end W11ChebyshevKrylovCond6Dag.NormalizedKrylovPolynomialExpansionAdapter
