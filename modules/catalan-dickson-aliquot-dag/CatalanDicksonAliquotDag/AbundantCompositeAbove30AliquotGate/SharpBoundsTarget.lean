import CatalanDicksonAliquotDag.Specs

open scoped Classical

namespace CatalanDicksonAliquotDag.AbundantCompositeAbove30AliquotGate


theorem abundant_above30_aliquot_gate_ok : CatalanDicksonAliquotDag.Specs.AbundantCompositeAbove30AliquotGateSpec := by
  intro hPrimeFixed _ hsmall htail n₀
  by_cases h : n₀ ≤ 30
  · exact hsmall n₀ h
  by_cases hp : Nat.Prime n₀
  · exact ⟨n₀, hPrimeFixed.2.1 n₀ hp⟩
  by_cases hf : n₀ = Specs.aliquotStep n₀
  · exact ⟨n₀, hPrimeFixed.2.2 n₀ hf.symm⟩
  exact htail n₀ (by omega) hp hf

end CatalanDicksonAliquotDag.AbundantCompositeAbove30AliquotGate
