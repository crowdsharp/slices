import AzumaHoeffdingMgfDag.Specs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace AzumaHoeffdingMgfDag.HyperbolicCoshLeExpHalfSqWitness

theorem cosh_le_exp_half_sq_ok : Specs.HyperbolicCoshLeExpHalfSqWitnessSpec := by
  intro z
  rw [← Real.cosh_eq]
  exact Real.cosh_le_exp_half_sq z

end AzumaHoeffdingMgfDag.HyperbolicCoshLeExpHalfSqWitness

#print axioms AzumaHoeffdingMgfDag.HyperbolicCoshLeExpHalfSqWitness.cosh_le_exp_half_sq_ok
