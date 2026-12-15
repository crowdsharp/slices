import W11ChebyshevKrylovCond9Dag.Specs
import Mathlib.Tactic.Ring.Basic

namespace W11ChebyshevKrylovCond9Dag.NormalizedKrylovPolynomialExpansionAdapter

theorem krylov_poly_id_ok : W11ChebyshevKrylovCond9Dag.Specs.NormalizedKrylovPolynomialExpansionAdapterSpec := by
  intro x
  ring1

#print axioms krylov_poly_id_ok

end W11ChebyshevKrylovCond9Dag.NormalizedKrylovPolynomialExpansionAdapter
