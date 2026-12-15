import VcgTruthfulMechanismDag.Specs

open scoped Classical

namespace VcgTruthfulMechanismDag.ClarkePivotNonnegativityWitness


theorem clarke_pivot_nonneg_ok : VcgTruthfulMechanismDag.Specs.ClarkePivotNonnegativityWitnessSpec := by
  intro n K b ωT ωN h i
  exact sub_nonneg.mpr (h i ωT)

end VcgTruthfulMechanismDag.ClarkePivotNonnegativityWitness
