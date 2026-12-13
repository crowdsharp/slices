import WeakHallGapDag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace WeakHallGapDag.DanilovSmallGapSharpnessWitness


theorem danilov_5234_gap17_ok : WeakHallGapDag.Specs.DanilovSmallGapSharpnessWitnessSpec := by
  constructor <;> norm_num

end WeakHallGapDag.DanilovSmallGapSharpnessWitness
