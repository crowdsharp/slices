import LamportByzantine3f1Dag.Specs

open scoped Classical

namespace LamportByzantine3f1Dag.ThreeNodeHexagonImpossibilityWitness


theorem hexagon_bft_imposs_ok : LamportByzantine3f1Dag.Specs.ThreeNodeHexagonImpossibilityWitnessSpec := by
  rintro ⟨left, right, hfalse, htrue, agreement⟩
  have h : true = false := (htrue false).1.symm.trans
    ((agreement true false).1.trans (hfalse true).2)
  cases h

end LamportByzantine3f1Dag.ThreeNodeHexagonImpossibilityWitness
