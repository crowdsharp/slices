import VcgTruthfulMechanismDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace VcgTruthfulMechanismDag.VcgIndividualRationalityWitness


theorem vcg_indiv_rational_ok : VcgTruthfulMechanismDag.Specs.VcgIndividualRationalityWitnessSpec := by
  intro n K v b ωT ωN hn h i
  linarith only [h i (ωN i), hn i (ωN i)]

end VcgTruthfulMechanismDag.VcgIndividualRationalityWitness
