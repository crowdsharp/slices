import EuclidMullinDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace EuclidMullinDag.UncoveredPrimesFrom11EuclidMullinGate

open EuclidMullinDag.Specs

theorem euclid_mullin_from11_gate_ok : EuclidMullinDag.Specs.UncoveredPrimesFrom11EuclidMullinGateSpec := by
  intro hsmall hlarge p hp
  by_cases h11 : 11 ≤ p
  · by_cases h13 : p = 13
    · exact hsmall p (by omega)
    by_cases h43 : p = 43
    · exact hsmall p (by omega)
    by_cases h53 : p = 53
    · exact hsmall p (by omega)
    exact hlarge p hp h11 h13 h43 h53
  · have hp2 := hp.two_le
    apply hsmall
    interval_cases p <;> norm_num at hp <;> norm_num

end EuclidMullinDag.UncoveredPrimesFrom11EuclidMullinGate
