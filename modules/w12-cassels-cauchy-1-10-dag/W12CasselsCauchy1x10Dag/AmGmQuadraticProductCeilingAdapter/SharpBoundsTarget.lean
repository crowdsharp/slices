import W12CasselsCauchy1x10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12CasselsCauchy1x10Dag.AmGmQuadraticProductCeilingAdapter


theorem amgm_prod_ceil_ok : W12CasselsCauchy1x10Dag.Specs.AmGmQuadraticProductCeilingAdapterSpec := by
  intro A B C hA hB h
  have hsum : 0 ≤ A + (10 : ℝ) * B :=
    add_nonneg hA (mul_nonneg (by norm_num) hB)
  have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hsum.trans h) hsum)
  nlinarith only [hprod, sq_nonneg (A - (10 : ℝ) * B)]

end W12CasselsCauchy1x10Dag.AmGmQuadraticProductCeilingAdapter
