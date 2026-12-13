import ShamirSecretDag.Specs
import Mathlib.LinearAlgebra.Vandermonde

open scoped Classical

namespace ShamirSecretDag.LagrangeVanishingAdapter


theorem lagrange_vanishing_ok : ShamirSecretDag.Specs.LagrangeVanishingDifferenceAdapterSpec := by
  intro p t _ d x hx he k
  have hz : d = 0 := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx he
  exact congrFun hz k

end ShamirSecretDag.LagrangeVanishingAdapter
