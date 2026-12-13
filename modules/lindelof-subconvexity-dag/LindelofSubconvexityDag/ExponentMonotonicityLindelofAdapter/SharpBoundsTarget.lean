import LindelofSubconvexityDag.Specs

open scoped Classical

namespace LindelofSubconvexityDag.ExponentMonotonicityLindelofAdapter


theorem lindelof_exp_monotone_ok : LindelofSubconvexityDag.Specs.ExponentMonotonicityLindelofAdapterSpec := by
  intro ε₁ ε₂ C₁ _ hε hC h t ht
  exact (h t ht).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hε) hC.le)

end LindelofSubconvexityDag.ExponentMonotonicityLindelofAdapter
