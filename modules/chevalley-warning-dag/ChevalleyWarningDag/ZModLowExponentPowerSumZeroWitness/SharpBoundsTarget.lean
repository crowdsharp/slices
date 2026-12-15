import ChevalleyWarningDag.Specs
import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace ChevalleyWarningDag.ZModLowExponentPowerSumZeroWitness


theorem zmod_pow_sum_zero_ok : ChevalleyWarningDag.Specs.ZModLowExponentPowerSumZeroWitnessSpec := by
  intro p e _ he
  apply FiniteField.sum_pow_lt_card_sub_one (ZMod p) e
  rwa [ZMod.card]

end ChevalleyWarningDag.ZModLowExponentPowerSumZeroWitness
