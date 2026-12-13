import ElliottHalberstamDag.Specs

open scoped Classical

namespace ElliottHalberstamDag.ModulusOneZeroDiscrepancyWitness


theorem mod_one_zero_eh_ok : ElliottHalberstamDag.Specs.ModulusOneZeroDiscrepancyWitnessSpec := by
  intro N
  simp [ElliottHalberstamDag.Specs.primeApDiscrepancy, Nat.mod_one]

end ElliottHalberstamDag.ModulusOneZeroDiscrepancyWitness
