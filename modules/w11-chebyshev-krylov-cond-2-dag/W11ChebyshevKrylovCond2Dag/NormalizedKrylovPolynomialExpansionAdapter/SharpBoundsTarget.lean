import W11ChebyshevKrylovCond2Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11ChebyshevKrylovCond2Dag.NormalizedKrylovPolynomialExpansionAdapter


theorem krylov_poly_id_ok : W11ChebyshevKrylovCond2Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring

end W11ChebyshevKrylovCond2Dag.NormalizedKrylovPolynomialExpansionAdapter
