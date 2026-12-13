import ThreeMols10Dag.Specs
import Mathlib.Logic.Equiv.Prod

open scoped Classical

namespace ThreeMols10Dag.SymbolRelabelingNormalizationAdapter


theorem symbol_relabeling_mols10_ok : ThreeMols10Dag.Specs.SymbolRelabelingNormalizationAdapterSpec := by
  intro A B π₁ π₂ hA _ hAB
  refine ⟨⟨fun i => π₁.bijective.comp (hA.1 i), fun j => π₁.bijective.comp (hA.2 j)⟩, ?_⟩
  intro p q h
  apply hAB
  exact (Equiv.prodCongr π₁ π₂).injective h

end ThreeMols10Dag.SymbolRelabelingNormalizationAdapter
