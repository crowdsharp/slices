import SquarefreePolyDag.Specs

namespace SquarefreePolyDag.PositiveLeadingCoeffSignSymmetryAdapter

theorem sign_sym_sqfree_poly_ok : Specs.PositiveLeadingCoeffSignSymmetryAdapterSpec := by
  intro P n
  simp [Polynomial.natDegree_neg]

#print axioms sign_sym_sqfree_poly_ok
end SquarefreePolyDag.PositiveLeadingCoeffSignSymmetryAdapter
