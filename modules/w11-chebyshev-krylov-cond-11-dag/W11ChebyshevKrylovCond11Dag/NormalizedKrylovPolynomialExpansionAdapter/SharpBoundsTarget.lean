import W11ChebyshevKrylovCond11Dag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace W11ChebyshevKrylovCond11Dag.NormalizedKrylovPolynomialExpansionAdapter


theorem krylov_poly_id_ok : W11ChebyshevKrylovCond11Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring

end W11ChebyshevKrylovCond11Dag.NormalizedKrylovPolynomialExpansionAdapter
