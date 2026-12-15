import MerkleDamgardDag.Specs
namespace MerkleDamgardDag.ReductionGate
open MerkleDamgardDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro mismatch _ equalLength D f iv m₁ m₂ hne hh
  by_cases lengths : m₁.length = m₂.length
  · by_cases states : mdChain f iv m₁ = mdChain f iv m₂
    · exact equalLength f iv m₁ m₂ lengths hne states
    · exact ⟨mdChain f iv m₁, mdChain f iv m₂, m₁.length, m₂.length, Or.inl states, hh⟩
  · exact mismatch f iv m₁ m₂ lengths hh
#print axioms reduction_gate_ok
end MerkleDamgardDag.ReductionGate
