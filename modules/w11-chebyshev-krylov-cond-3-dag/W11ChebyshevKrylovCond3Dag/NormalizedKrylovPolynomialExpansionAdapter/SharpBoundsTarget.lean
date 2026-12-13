import W11ChebyshevKrylovCond3Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11ChebyshevKrylovCond3Dag.NormalizedKrylovPolynomialExpansionAdapter


theorem krylov_poly_id_ok : W11ChebyshevKrylovCond3Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring

end W11ChebyshevKrylovCond3Dag.NormalizedKrylovPolynomialExpansionAdapter
