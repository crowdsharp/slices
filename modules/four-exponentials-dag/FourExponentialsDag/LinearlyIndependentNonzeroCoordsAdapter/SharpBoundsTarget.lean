import FourExponentialsDag.Specs

open scoped Classical

namespace FourExponentialsDag.LinearlyIndependentNonzeroCoordsAdapter


theorem q_lin_indep_nonzero_ok : FourExponentialsDag.Specs.LinearlyIndependentNonzeroCoordsAdapterSpec := by
  intro x₁ x₂ h
  constructor
  · intro hz
    exact one_ne_zero (h 1 0 (by simp [hz])).1
  · intro hz
    exact one_ne_zero (h 0 1 (by simp [hz])).2

end FourExponentialsDag.LinearlyIndependentNonzeroCoordsAdapter
