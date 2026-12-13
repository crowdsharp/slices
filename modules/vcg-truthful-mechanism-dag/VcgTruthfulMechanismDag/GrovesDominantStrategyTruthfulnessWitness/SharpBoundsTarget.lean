import VcgTruthfulMechanismDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace VcgTruthfulMechanismDag.GrovesDominantStrategyTruthfulnessWitness


theorem groves_truthfulness_ok : VcgTruthfulMechanismDag.Specs.GrovesDominantStrategyTruthfulnessWitnessSpec := by
  intro n K v b ωT ωL ωN h i pT pL
  dsimp [pT, pL]
  linarith only [h i ωL]

end VcgTruthfulMechanismDag.GrovesDominantStrategyTruthfulnessWitness
