import Gl3SubconvexityDag.Specs

open scoped Classical

namespace Gl3SubconvexityDag.HybridConductorHeightMonotoneAdapter


theorem hybrid_qt_monotone_ok : Gl3SubconvexityDag.Specs.HybridConductorHeightMonotoneAdapterSpec := by
  intro ε₁ ε₂ C₁ _ hε hC h q _ χ t hq hχ ht
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hbase : 1 ≤ (q : ℝ) * |t| := one_le_mul_of_one_le_of_one_le hq' ht
  exact (h q χ t hq hχ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hbase hε) hC.le)

end Gl3SubconvexityDag.HybridConductorHeightMonotoneAdapter
