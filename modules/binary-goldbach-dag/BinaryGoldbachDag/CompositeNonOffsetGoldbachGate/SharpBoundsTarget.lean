import BinaryGoldbachDag.Specs

open scoped Classical

namespace BinaryGoldbachDag.CompositeNonOffsetGoldbachGate


theorem composite_non_offset_gate_ok : BinaryGoldbachDag.Specs.CompositeNonOffsetGoldbachGateSpec := by
  intro hmid hsmall hmedium htail n hn
  change Specs.HasGoldbachPartition n
  by_cases hs : n ≤ 2500
  · exact hsmall n hn hs
  by_cases hm : n ≤ 5000
  · exact hmedium n (by omega) hm
  by_cases hp : n.Prime ∨ (2*n-3).Prime
  · exact hmid n hn (hp.imp id (fun h => ⟨by omega,h⟩))
  · exact htail n (by omega) (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))

end BinaryGoldbachDag.CompositeNonOffsetGoldbachGate
