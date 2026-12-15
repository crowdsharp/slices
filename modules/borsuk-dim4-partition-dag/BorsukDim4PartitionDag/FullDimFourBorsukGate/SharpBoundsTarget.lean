import BorsukDim4PartitionDag.Specs

open scoped Classical

namespace BorsukDim4PartitionDag.FullDimFourBorsukGate


theorem full_dim4_borsuk_gate_ok : BorsukDim4PartitionDag.Specs.FullDimFourBorsukGateSpec := by
  intro _ hplanar _ htail X hdiam
  by_cases h : ∀ x ∈ X, x 2 = 0 ∧ x 3 = 0
  · exact hplanar X hdiam h
  · have hne : X.Nonempty := by
      by_contra hEmpty
      exact h (fun x hx => (hEmpty ⟨x, hx⟩).elim)
    exact htail X hne hdiam h

end BorsukDim4PartitionDag.FullDimFourBorsukGate
