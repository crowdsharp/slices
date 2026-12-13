import SiegelZerosDag.Specs
import Mathlib.NumberTheory.LSeries.Nonvanishing

open scoped Classical

namespace SiegelZerosDag.OneLineDirichletNonvanishingWitness


theorem one_line_dirichlet_nonvanish_ok : SiegelZerosDag.Specs.OneLineDirichletNonvanishingWitnessSpec := by
  intro q _ χ _ hχ
  exact χ.LFunction_apply_one_ne_zero hχ

end SiegelZerosDag.OneLineDirichletNonvanishingWitness
