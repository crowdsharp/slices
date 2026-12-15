import W11ChebyshevKrylovCond8Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11ChebyshevKrylovCond8Dag.NormalizedKrylovPolynomialExpansionAdapter


theorem krylov_poly_id_ok : W11ChebyshevKrylovCond8Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring

end W11ChebyshevKrylovCond8Dag.NormalizedKrylovPolynomialExpansionAdapter
