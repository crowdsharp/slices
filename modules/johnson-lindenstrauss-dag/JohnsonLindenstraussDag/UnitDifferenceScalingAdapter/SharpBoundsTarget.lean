import JohnsonLindenstraussDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace JohnsonLindenstraussDag.UnitDifferenceScalingAdapter


theorem unit_diff_scaling_jl_ok : JohnsonLindenstraussDag.Specs.UnitDifferenceScalingAdapterSpec := by
  intro n D k X A ε _ _ h u v
  by_cases hpos : 0 < ∑ j : Fin D, (X u j - X v j) ^ 2
  · exact h u v hpos
  · have hsum : (∑ j : Fin D, (X u j - X v j) ^ 2) = 0 :=
      le_antisymm (le_of_not_gt hpos) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hz (j : Fin D) : X u j - X v j = 0 := sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (X u j - X v j))).mp hsum
        j (Finset.mem_univ _))
    simp [hz]

end JohnsonLindenstraussDag.UnitDifferenceScalingAdapter
