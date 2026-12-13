import TotientSummatoryDag.Specs

open scoped Classical

namespace TotientSummatoryDag.GaussDivisorTotientIdentityWitness


theorem gauss_divisor_totient_ok : TotientSummatoryDag.Specs.GaussDivisorTotientIdentityWitnessSpec := by
  intro m _
  exact Nat.sum_totient m

end TotientSummatoryDag.GaussDivisorTotientIdentityWitness
