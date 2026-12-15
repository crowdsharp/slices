import CayleyHamilton2x2Dag.Specs
import Mathlib.Algebra.BigOperators.Fin
namespace CayleyHamilton2x2Dag.FinTwoProductExpansionAdapter
open CayleyHamilton2x2Dag.Specs
theorem fin_two_product_expansion_ok : FinTwoProductExpansionAdapterSpec := by
  intro R _ A i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
#print axioms fin_two_product_expansion_ok
end CayleyHamilton2x2Dag.FinTwoProductExpansionAdapter
