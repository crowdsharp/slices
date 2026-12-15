import ChevalleyWarningDag.Specs
import Mathlib.FieldTheory.ChevalleyWarning

open scoped Classical

namespace ChevalleyWarningDag.LowDegreeMvPolyGridSumZeroWitness


theorem low_deg_grid_sum_zero_ok : ChevalleyWarningDag.Specs.LowDegreeMvPolyGridSumZeroWitnessSpec := by
  classical
  intro p n _ Q _ hQ
  apply MvPolynomial.sum_eval_eq_zero Q
  simpa only [ZMod.card, Fintype.card_fin, Nat.mul_comm] using hQ

end ChevalleyWarningDag.LowDegreeMvPolyGridSumZeroWitness
